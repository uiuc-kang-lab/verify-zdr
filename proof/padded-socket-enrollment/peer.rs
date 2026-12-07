use confined_boundary::{effects,registry::Exchange,socket_route::{self,ClientPeer,ServicePeer},policy::Policy as Expected};
use confined_tee::{channel::{client_primitives,server_primitives},noise::Primitives};
use std::net::{TcpListener,TcpStream};

struct Wire(TcpStream);
impl effects::Io for Wire {
    fn write_all(&mut self,b:&[u8])->bool {std::io::Write::write_all(&mut self.0,b).is_ok()}
    fn read_exact(&mut self,b:&mut[u8])->bool {std::io::Read::read_exact(&mut self.0,b).is_ok()}
    fn flush(&mut self)->bool {std::io::Write::flush(&mut self.0).is_ok()}
}

fn connection()->(ClientPeer<Wire,Primitives>,ServicePeer<Wire,Primitives>) {
    let listener=TcpListener::bind(("127.0.0.1",0)).unwrap();
    let client=TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (server,_)=listener.accept().unwrap();
    assert_eq!(client.local_addr().unwrap(),server.peer_addr().unwrap());
    assert_eq!(client.peer_addr().unwrap(),server.local_addr().unwrap());
    for stream in [&client,&server] {
        stream.set_read_timeout(Some(Duration::from_secs(15))).unwrap();
        stream.set_write_timeout(Some(Duration::from_secs(15))).unwrap();
    }
    let service=std::thread::spawn(move||{
        let mut issuer=TestAuthority{checks:0,issued:None};
        let p=policy();
        let d=[p.deployment.executable,p.deployment.model,p.deployment.tokenizer,p.deployment.configuration];
        let mut sp=server_primitives(&mut issuer,Box::new(DefaultResolver)).unwrap();
        socket_route::accept(Wire(server),&mut sp,&d).unwrap()
    });
    let p=policy();
    let d=[p.deployment.executable,p.deployment.model,p.deployment.tokenizer,p.deployment.configuration];
    let expected=Expected{platform:p.platform.as_bytes(),measurement:&p.measurement,deployment:&d};
    let mut verifier=TestAuthority{checks:0,issued:None};
    let mut vp=client_primitives(&mut verifier,Box::new(DefaultResolver));
    let c=socket_route::connect(Wire(client),&mut vp,expected,[9;32]).unwrap();
    assert_eq!(verifier.checks,1);
    (c,service.join().unwrap())
}

fn main(){
    let (ca,sa)=connection();let (cb,sb)=connection();let (cc,sc)=connection();
    let body=b"ZNR1\0\0\0\x02private".as_slice();
    let mut exchange=Exchange::new();
    assert!(socket_route::enroll(&mut exchange,4,7,ca,sb,body).is_none());
    assert!(socket_route::enroll(&mut exchange,4,7,cb,sa,body).is_none());
    println!("crossed same policy and challenge: 2 refused, 0 seats allocated");
    let mut route=socket_route::enroll(&mut exchange,4,7,cc,sc,body).unwrap();
    let a=route.address();
    assert!(route.admitted_request());assert_eq!((a.context,a.attempt,a.socket),(4,7,0));
    let recorded=exchange.request_wire(a).unwrap();
    let mut actual=vec![0;16425];
    assert!(route.transfer(&mut actual));
    assert_eq!(recorded,actual);assert_eq!(&actual[..4],&16421u32.to_be_bytes());
    assert!(!route.transfer(&mut actual));
    println!("honest socket=0 channel request=16425 exact, second transfer refused");
}
