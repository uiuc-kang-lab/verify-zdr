use confined_boundary::{addressed::Address,composition::Handler,effects,issued,registry::Exchange,Completion};
use confined_tee::channel::{client_primitives,server_primitives};
include!("receipt_hash.in");
struct Echo { bodies:Vec<Vec<u8>> }
impl Handler for Echo {
    fn invoke(&mut self,input:&[u8],out:&mut[u8])->Completion {
        self.bodies.push(input.to_vec());
        out[..input.len()-8].copy_from_slice(&input[8..]);
        Completion::Complete(input.len()-8)
    }
}
struct Sink {bytes:Vec<u8>,cap:usize}
impl effects::Io for Sink {
    fn write_all(&mut self,b:&[u8])->bool {
        let n=b.len().min(self.cap.saturating_sub(self.bytes.len()));
        self.bytes.extend_from_slice(&b[..n]);
        n==b.len()
    }
    fn read_exact(&mut self,_:&mut[u8])->bool {false}
    fn flush(&mut self)->bool {true}
}
fn main(){
    let mut issuers=std::array::from_fn::<_,4,_>(|_|TestAuthority{checks:0,issued:None});
    let mut verifiers=std::array::from_fn::<_,4,_>(|_|TestAuthority{checks:0,issued:None});
    let mut x=Exchange::new();
    let mut addresses=Vec::new();
    let (q,r)=(16_392,61_440);
    let prompts=["first","second","third","bad"];
    for (i,(issuer,verifier)) in issuers.iter_mut().zip(verifiers.iter_mut()).enumerate() {
        let policy=policy();
        let fields=[policy.deployment.executable,policy.deployment.model,policy.deployment.tokenizer,policy.deployment.configuration];
        let expected=confined_boundary::policy::Policy{platform:policy.platform.as_bytes(),measurement:&policy.measurement,deployment:&fields};
        let nonce=[i as u8+1;32];
        let mut sp=server_primitives(issuer,Box::new(DefaultResolver)).unwrap();
        let start=confined_boundary::server::start(&mut sp,&nonce,&fields,q as u32,r as u32).unwrap();
        let mut offer=vec![0;start.offer_length()];assert!(start.encode(&mut offer));
        let mut first=[0;48];let mut second=[0;48];
        let accepted=confined_boundary::client::approve(&mut client_primitives(verifier,Box::new(DefaultResolver)),expected,&nonce,&offer,&mut first).unwrap();
        let ready=issued::finish(start,&first,&mut second).unwrap();
        let c=accepted.finish(&second).unwrap();
        let mut body=b"ZNR1\0\0\0\x02".to_vec();body.extend_from_slice(prompts[i].as_bytes());
        if i==3 {body[7]=0;}
        let (a,ok)=x.enroll(4,7+i,c,ready,&body);assert_eq!(a.socket,i);assert_eq!(ok,i!=3);
        assert_eq!(x.request_wire(a).map(|w|w.len()),if ok{Some(q+33)}else{None});
        body.fill(0);addresses.push(a);
    }
    let mut h=Echo{bodies:Vec::new()};
    let mut rx=vec![0;q+13];let mut opened=vec![0;q+9];let mut data=vec![0;r+10];let mut tx=vec![0;r+14];
    let mut frames=[vec![0xa5;r+34],vec![0xa5;r+34],vec![0xa5;r+34]];
    let first=addresses[0];let mixed=Address{attempt:addresses[1].attempt,..first};
    assert!(x.request_wire(mixed).is_none());
    assert!(!x.publish(mixed,&mut h,&mut rx,&mut opened,&mut data,&mut tx,&mut frames[0]));
    assert!(h.bodies.is_empty() && frames[0].iter().all(|&v|v==0xa5));
    for &i in &[1usize,2,0] {
        assert!(x.publish(addresses[i],&mut h,&mut rx,&mut opened,&mut data,&mut tx,&mut frames[i]));
        assert_eq!(&h.bodies.last().unwrap()[8..],prompts[i].as_bytes());
        assert!(x.request_wire(addresses[i]).is_none());
        assert!(!x.publish(addresses[i],&mut h,&mut rx,&mut opened,&mut data,&mut tx,&mut frames[i]));
    }
    assert_eq!(h.bodies.len(),3);
    let mut sink=Sink{bytes:Vec::new(),cap:36};
    assert!(x.poll::<_,ReceiptHash>(mixed,&mut sink,&frames[0],&mut tx,&mut data).is_none());
    assert!(sink.bytes.is_empty());
    for &i in &[2usize,0,1] {
        sink.bytes.clear();sink.cap=if i==2{35}else{36};
        let v=x.poll::<_,ReceiptHash>(addresses[i],&mut sink,&frames[i],&mut tx,&mut data);
        let mut receipt=vec![0,0,0,32];receipt.extend_from_slice(&Sha256::digest(&frames[i][4..]));
        assert_eq!(sink.bytes,&receipt[..sink.cap]);
        if i==2 {assert!(v.is_none());} else {assert_eq!(&v.unwrap()[10..],prompts[i].as_bytes());}
        let before=sink.bytes.len();
        assert!(x.poll::<_,ReceiptHash>(addresses[i],&mut sink,&frames[i],&mut tx,&mut data).is_none());
        assert_eq!(sink.bytes.len(),before);
        println!("socket={i} receipt={} release={}",before,i!=2);
    }
}
