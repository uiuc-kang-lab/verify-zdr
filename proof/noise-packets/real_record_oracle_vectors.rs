// The checker prefixes the frozen resident admission's independent source providers and two-peer bootstrap.
use ports::{In,Out,TrafficOracle};
use ports::first_read_pool::flight_stream::flight_history::{FirstFlight,HandshakeOracle,query_driver::Call};
use application_scheduler::qualify_real_records;

#[derive(Clone,Copy,PartialEq,Debug)]
enum Change { None, WrongRequestCipher, WrongResponseCipher, WrongReceipt, WrongAuthorizedResponse,
    ForeignResponseReceive, DifferentHandshake, WrongPrivateId, WrongNamedBody, CrossPort, Reordered, WrongAddress, AbsentPort }
struct Game { real:SnowGame, change:Change }
impl HandshakeOracle for Game {
    type Reply=FirstFlight;
    fn first(&mut self,c:Call)->Option<FirstFlight>{self.real.first(c)}
    fn respond(&mut self,c:Call,f:FirstFlight)->Option<FirstFlight>{self.real.respond(c,f)}
}
impl TrafficOracle for Game {
    fn apply(&mut self,c:Call,input:In)->Out {
        let changed=match (self.change,c.context,input) {
            (Change::WrongRequestCipher,1,In::Request(mut v,b))=>{*v.last_mut().unwrap()^=1;In::Request(v,b)},
            (Change::WrongResponseCipher,1,In::Response(mut v,b))=>{*v.last_mut().unwrap()^=1;In::Response(v,b)},
            (_,_,v)=>v,
        };
        let mut o=self.real.apply(c,changed);
        if self.change==Change::WrongReceipt && c.context==1 {
            if let Out::Receipt(d)=&mut o {d[31]^=1;}
        }
        o
    }
}
fn send_frame(m:&mut Machine,s:Side,id:usize)->Vec<u8>{
    let mut frame=Vec::new();
    while let Some(n)=m.next_write(s,id){
        let Outcome::Bytes(b)=m.step(s,id,Event::Write(Transfer::Progress(n.min(4)))) else {panic!()};
        frame.extend(b);
    }
    assert!(matches!(m.step(s,id,Event::Flush(true)),Outcome::Applied(true)));
    frame
}
fn receive_frame(m:&mut Machine,s:Side,id:usize,data:&[u8]){
    let mut i=0;
    while let Some(n)=m.next_read(s,id){
        let end=i+n.min(3);
        assert!(matches!(m.step(s,id,Event::Read(Transfer::Progress(&data[i..end]))),Outcome::Applied(true)));
        i=end;
    }
    assert_eq!(i,data.len());
    assert!(matches!(m.step(s,id,Event::Dispatch),Outcome::Applied(true)));
}
fn trial(change:Change){
    let mut pool=Pool::new();
    let contexts=[1,0];
    let mut m=bootstrap(&mut pool,&contexts,change==Change::DifferentHandshake,change);
    let id=*b"named-id";
    let body=b"private input";
    let mut req=[Vec::new(),Vec::new()];
    let mut resp=[Vec::new(),Vec::new()];
    for a in [0,1]{
        let record=[&[1u8][..],&id,body].concat();
        assert!(matches!(m.step(Side::Client,a,Event::SendRecord(record,false)),Outcome::Applied(true)));
        req[a]=send_frame(&mut m,Side::Client,a);
    }
    for a in [1,0]{receive_frame(&mut m,Side::Server,contexts[a],&req[a]);}
    for a in [0,1]{
        let result=if a==0 && change==Change::WrongAuthorizedResponse{b"forged"}else{b"result"};
        let record=[&[2u8][..],&id,&[0],result].concat();
        assert!(matches!(m.step(Side::Server,contexts[a],Event::SendRecord(record,false)),Outcome::Applied(true)));
        resp[a]=send_frame(&mut m,Side::Server,contexts[a]);
    }
    for a in [1,0]{
        let source=if a==0 && change==Change::ForeignResponseReceive {1} else {a};
        receive_frame(&mut m,Side::Client,a,&resp[source]);
    }
    let mut ports=[2,5,6,9];
    let mut context=contexts[0];
    let mut expected_id=id;
    let mut named_body=&body[..];
    match change {
        Change::WrongPrivateId=>expected_id[0]^=1,
        Change::WrongNamedBody=>named_body=b"another input",
        Change::CrossPort=>ports[1]=4,
        Change::Reordered=>ports.swap(0,1),
        Change::WrongAddress=>context=0,
        Change::AbsentPort=>ports[3]=11,
        _=>(),
    }
    let mut hash_provider=provider([42;32]);
    let cert=qualify_real_records(&m,&mut pool,0,context,ports,&expected_id,named_body,&mut Echo,32,&mut hash_provider);
    assert_eq!(cert.is_some(),matches!(change,Change::None|Change::DifferentHandshake));
    assert!(qualify_real_records(&m,&mut pool,1,contexts[1],[3,4,7,8],&id,body,&mut Echo,32,&mut hash_provider).is_some()
            ==(change!=Change::DifferentHandshake));
    if cert.is_some(){assert!(qualify_real_records(&m,&mut pool,0,context,ports,&id,body,&mut Echo,32,&mut hash_provider).is_none());}
}
struct Echo;
impl Handler for Echo {
    fn invoke(&mut self,body:&[u8],out:&mut[u8])->Completion {
        let answer=if body==b"private input" {b"result"} else {b"other!"};
        out[..6].copy_from_slice(answer);Completion::Complete(6)
    }
}
fn main(){
    use Change::*;
    for c in [None,WrongRequestCipher,WrongResponseCipher,WrongReceipt,WrongAuthorizedResponse,ForeignResponseReceive,
              DifferentHandshake,WrongPrivateId,WrongNamedBody,CrossPort,Reordered,WrongAddress,AbsentPort] {
        trial(c); println!("{c:?}");
    }
}
