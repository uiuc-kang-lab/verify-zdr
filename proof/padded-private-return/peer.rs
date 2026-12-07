use confined_boundary::{addressed::Address, composition::Handler, private_return::{publish,complete_fresh}, issued, effects, Completion};
use confined_tee::channel::{client_primitives,server_primitives};
include!("receipt_hash.in");

struct Answer { calls:usize }
impl Handler for Answer {
    fn invoke(&mut self,req:&[u8],out:&mut[u8])->Completion {
        assert_eq!(req,b"input");
        self.calls+=1;
        out[..6].copy_from_slice(b"answer");
        Completion::Complete(6)
    }
}
struct Sink {bytes:Vec<u8>, limit:usize}
impl effects::Io for Sink {
    fn write_all(&mut self,input:&[u8])->bool {
        let len=input.len().min(self.limit.saturating_sub(self.bytes.len()));
        self.bytes.extend_from_slice(&input[..len]);
        len==input.len()
    }
    fn read_exact(&mut self,_:&mut[u8])->bool {false}
    fn flush(&mut self)->bool {true}
}
fn main() {
    for (name,limit,wrong_socket) in [("complete",36,false),("short",35,false),("misaddressed",36,true)] {
        let mut issuer=TestAuthority{checks:0,issued:None};
        let mut verifier=TestAuthority{checks:0,issued:None};
        let policy=policy();
        let fields=[policy.deployment.executable,policy.deployment.model,policy.deployment.tokenizer,policy.deployment.configuration];
        let expected=confined_boundary::policy::Policy{platform:policy.platform.as_bytes(),measurement:&policy.measurement,deployment:&fields};
        let (q,r)=(16_392,61_440);
        let nonce=[9;32];
        let mut sp=server_primitives(&mut issuer,Box::new(DefaultResolver)).unwrap();
        let start=confined_boundary::server::start(&mut sp,&nonce,&fields,q as u32,r as u32).unwrap();
        let mut offer=vec![0;start.offer_length()];assert!(start.encode(&mut offer));
        let mut first=[0;48];let mut second=[0;48];
        let accepted=confined_boundary::client::approve(&mut client_primitives(&mut verifier,Box::new(DefaultResolver)),expected,&nonce,&offer,&mut first).unwrap();
        let ready=issued::finish(start,&first,&mut second).unwrap();
        let client=accepted.finish(&second).unwrap();
        let mut req=vec![0;q+33];
        let pending=client.padded_send(&[0;8],b"input",&mut vec![0;q+9],&mut vec![0;q+13],&mut req).unwrap();
        let mut wire=vec![0;r+34];
        let addr=Address{context:4,attempt:7,socket:2};
        let mut handler=Answer{calls:0};
        let held=publish(addr,ready,pending,&mut handler,&req,&mut vec![0;q+13],&mut vec![0;q+9],
            &mut vec![0;r+10],&mut vec![0;r+14],&mut wire).unwrap();
        let mut sink=Sink{bytes:vec![],limit};
        let mut dest=vec![0xa5;r+10];
        let polled=Address{socket:if wrong_socket {3}else{2},..addr};
        let reply=complete_fresh::<_,_,ReceiptHash>(held,polled,&mut sink,&wire,&mut vec![0;r+14],&mut dest);
        let mut receipt=vec![0,0,0,32];receipt.extend_from_slice(&Sha256::digest(&wire[4..]));
        assert_eq!(handler.calls,1); assert_eq!(verifier.checks,1);
        if wrong_socket {assert!(sink.bytes.is_empty() && reply.is_none());}
        else {
            assert_eq!(sink.bytes,&receipt[..limit]);
            if limit==36 {
                let m=reply.unwrap();
                assert_eq!(&dest[..10],&[2,0,0,0,0,0,0,0,0,0]);
                assert_eq!(&m[..10],&dest[..10]);assert_eq!(&m[10..],b"answer");
            }else{assert!(reply.is_none() && dest.iter().all(|&b|b==0));}
        }
        println!("{name} frame={} receipt={} private={}",wire.len(),sink.bytes.len(),if name=="complete"{6}else{0});
    }
}
