use confined_boundary::{composition::Handler, effects, issued, private_return::publish, registry::Registry, Completion};
use confined_tee::channel::{client_primitives,server_primitives};
include!("receipt_hash.in");

struct Answer;
impl Handler for Answer {
    fn invoke(&mut self, req:&[u8], out:&mut[u8])->Completion {
        out[..req.len()].copy_from_slice(req);
        Completion::Complete(req.len())
    }
}
struct Sink(Vec<u8>);
impl effects::Io for Sink {
    fn write_all(&mut self,input:&[u8])->bool {self.0.extend_from_slice(input);true}
    fn read_exact(&mut self,_:&mut[u8])->bool {false}
    fn flush(&mut self)->bool {true}
}

fn main() {
    let mut registry=Registry::new();
    let addresses=[registry.enroll(4,7),registry.enroll(4,8)];
    let mut frames=Vec::new();
    let mut issuers=[TestAuthority{checks:0,issued:None},TestAuthority{checks:0,issued:None}];
    let mut verifiers=[TestAuthority{checks:0,issued:None},TestAuthority{checks:0,issued:None}];
    let (q,r)=(16_392,61_440);
    for (i,(issuer,verifier)) in issuers.iter_mut().zip(verifiers.iter_mut()).enumerate() {
        let policy=policy();
        let fields=[policy.deployment.executable,policy.deployment.model,policy.deployment.tokenizer,policy.deployment.configuration];
        let expected=confined_boundary::policy::Policy{platform:policy.platform.as_bytes(),measurement:&policy.measurement,deployment:&fields};
        let nonce=[9+i as u8;32];
        let mut sp=server_primitives(issuer,Box::new(DefaultResolver)).unwrap();
        let start=confined_boundary::server::start(&mut sp,&nonce,&fields,q as u32,r as u32).unwrap();
        let mut offer=vec![0;start.offer_length()];assert!(start.encode(&mut offer));
        let mut first=[0;48];let mut second=[0;48];
        let accepted=confined_boundary::client::approve(&mut client_primitives(verifier,Box::new(DefaultResolver)),expected,&nonce,&offer,&mut first).unwrap();
        let ready=issued::finish(start,&first,&mut second).unwrap();
        let mut request=vec![0;q+33];
        let msg=if i==0 {&b"first"[..]}else{&b"second"[..]};
        let awaiting=accepted.finish(&second).unwrap().padded_send(&[0;8],msg,&mut vec![0;q+9],&mut vec![0;q+13],&mut request).unwrap();
        let mut wire=vec![0;r+34];
        let held=publish(addresses[i],ready,awaiting,&mut Answer,&request,&mut vec![0;q+13],&mut vec![0;q+9],
            &mut vec![0;r+10],&mut vec![0;r+14],&mut wire).unwrap();
        assert!(registry.install(held).is_none());
        frames.push(wire);
    }
    let mut sink=Sink(vec![]);let mut scratch=vec![0;r+14];let mut dest=vec![0;r+10];
    let mut wrong=addresses[1];wrong.attempt=addresses[0].attempt;
    assert!(registry.complete::<_,ReceiptHash>(wrong,&mut sink,&frames[1],&mut scratch,&mut dest).is_none());
    assert!(sink.0.is_empty());
    for &i in &[1,0] {
        let reply=registry.complete::<_,ReceiptHash>(addresses[i],&mut sink,&frames[i],&mut scratch,&mut dest).unwrap();
        let msg=if i==0 {&b"first"[..]}else{&b"second"[..]};
        assert_eq!(&reply[10..],msg);
        let mut receipt=vec![0,0,0,32];receipt.extend_from_slice(&Sha256::digest(&frames[i][4..]));
        assert_eq!(&sink.0[sink.0.len()-36..],receipt);
        let len=sink.0.len();
        assert!(registry.complete::<_,ReceiptHash>(addresses[i],&mut sink,&frames[i],&mut scratch,&mut dest).is_none());
        assert_eq!(sink.0.len(),len);
        println!("socket={i} receipt=36 private={} replay=0",msg.len());
    }
}
