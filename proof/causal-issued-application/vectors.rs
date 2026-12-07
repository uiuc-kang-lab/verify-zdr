// Test-only, named non-Nitro policy. The development marker is never a COSE
// attestation. Both participants use the ordinary production Snow implementation.
// BASE_TRANSPORT_AND_RESTRICTED_ISSUER
use b::{client,header::{self,Began,Edge},issued_experiment::{self as ex,End as Outcome},policy,private_peer};
use b::effects::Hash as PacketHash;

const NONCE:[u8;32]=[9;32];
const ID:[u8;8]=[7;8];
const RETURN:&[u8]=b"private fixture result";
struct TestHash;
impl PacketHash for TestHash {
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!()}
    fn sha256(x:&[u8])->[u8;32]{digest(x)}
}
struct FixtureIdentity {binding:[u8;32],marker:[u8;2]}
impl client::Primitives for FixtureIdentity {
    type Handshake=nk::Handshake<noise::Primitives>;
    fn authenticated(_:Seq<u8>,_:client::Claims)->bool{unreachable!()}
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!()}
    fn verify_evidence(&mut self,doc:&[u8])->Option<client::Claims>{
        if doc!=self.marker {return None;}
        Some(client::Claims{platform:b"public-unit-fixture".to_vec(),measurement:b"test".to_vec(),debug:false,
            application_enclave:true,tcb:policy::Tcb::UpToDate,binding:self.binding})
    }
    fn sha256(x:&[u8])->[u8;32]{digest(x)}
    fn build_initiator(&mut self,key:&[u8;32],binding:&[u8;32])->Option<Self::Handshake>{
        Some(nk::Handshake::initiator(engine(88),key,binding))
    }
}
fn frame(bytes:&[u8])->Vec<u8>{[&(bytes.len() as u32).to_be_bytes()[..],bytes].concat()}
#[derive(Default)]
struct Bus {input:Vec<u8>,output:Vec<u8>,read:usize,fail_receipt:bool,short_header:bool,replace:bool,flushes:usize}
#[derive(Clone)]
struct Pipe{bus:Rc<RefCell<Bus>>,server:bool}
impl Io for Pipe {
    fn observed(&self)->Seq<u8>{unreachable!()}
    fn received(&self)->Seq<u8>{unreachable!()}
    fn read_exact(&mut self,dst:&mut[u8])->bool{
        assert!(self.server);
        let mut b=self.bus.borrow_mut();let n=(b.input.len()-b.read).min(dst.len());
        dst[..n].copy_from_slice(&b.input[b.read..b.read+n]);b.read+=n;
        if b.replace && n>=256 {dst[n-1]^=1;}
        n==dst.len()
    }
    fn write_all(&mut self,bytes:&[u8])->bool{
        let mut b=self.bus.borrow_mut();
        if self.server {b.output.extend_from_slice(bytes);}
        else if b.short_header && b.input.len()==88 {b.input.extend_from_slice(&bytes[..1]);return false;}
        else {b.input.extend_from_slice(bytes);}
        true
    }
    fn flush(&mut self)->bool{
        let mut b=self.bus.borrow_mut();
        if !self.server {b.flushes+=1;if b.flushes==2 && b.fail_receipt{return false;}}
        true
    }
}
struct ExampleHandler {body:Vec<u8>,calls:Rc<RefCell<usize>>}
impl Handler for ExampleHandler {
    fn ready(&self)->bool{unreachable!()}
    fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)>{unreachable!()}
    fn allowed(&self,_:Seq<u8>,_:Seq<u8>,_:Completion)->bool{unreachable!()}
    fn invoke(&mut self,request:&[u8],out:&mut[u8])->Completion{
        assert_eq!(request,self.body);*self.calls.borrow_mut()+=1;
        out[..RETURN.len()].copy_from_slice(RETURN);Completion::Complete(RETURN.len())
    }
}
#[derive(Clone,Copy,PartialEq)]
enum Mode{Success,Stop,HeaderCut,Replace,Flush}
fn grant<S,I:Io,H:Handler>(s:bridge::Local<S,I,H>,owner:usize)->bridge::Grant<S,I,H>{
    match bridge::poll(s,owner,false){bridge::Poll::Ready(r)=>r,_=>panic!("address")}
}
fn run(bits:u16,k:usize,mode:Mode) {
    let owner=19;
    let mut dep=[[0;32];4];dep[3]=digest(&preimage::configuration(10000,64));
    let issuer=Restricted{mode:0,log:Rc::new(RefCell::new(Vec::new()))};
    let provider=Provider::<_,_,_,HashChoiceOnly>::new(b::noise::Noise::<_,SharedHash<HashChoiceOnly>>::new(engine(41)),
        issuer,Audit,Request{context:owner,nonce:[0;32],fields:dep,req:10000,rsp:64},Ghost::assume_new());
    let bus=Rc::new(RefCell::new(Bus{input:frame(&NONCE),..Bus::default()}));
    let client_io=Pipe{bus:bus.clone(),server:false};let server_io=Pipe{bus:bus.clone(),server:true};
    let mut body=vec![b'x';231+bits as usize];body[..8].copy_from_slice(b"ZNR1\0\0\0\x01");
    let calls=Rc::new(RefCell::new(0));let handler=ExampleHandler{body:body.clone(),calls:calls.clone()};
    let seeded=bridge::enroll(provider,server_io,handler);
    let offered=bridge::offer(grant(seeded,owner)).ok().unwrap();
    let encoded=bus.borrow().output[4..].to_vec();
    let offer=b::offer::decode(&encoded).unwrap();
    assert!(b::attestation_parser::decode(offer.evidence).is_none());
    assert!(nitro_client::verify_claims(&Audit,offer.evidence).is_none());
    let binding=digest(&preimage::binding(&NONCE,&offer.key,&digest(&preimage::deployment(&dep))));
    let mut client=FixtureIdentity{binding,marker:[0xff,offer.key[0]]};
    let mut first=[0u8;48];
    let checked=client::approve(&mut client,policy::Policy{platform:b"public-unit-fixture",measurement:b"test",
        deployment:&dep},&NONCE,&encoded,&mut first).unwrap();
    bus.borrow_mut().input.extend(frame(&first));
    let before=bus.borrow().output.len();
    let live=bridge::first(grant(offered,owner)).ok().unwrap();
    let second=bus.borrow().output[before+4..].to_vec();
    let established=checked.finish(&second).unwrap();
    let (private,wire,mut ready)=private_peer::submit(established,owner,&ID,&body).unwrap();
    let mut io=client_io;
    let base=16384;let pc=0x56c474;
    let edge=Edge{owner,pc,next:pc+4,base,address:base+body.len() as u64-16,width:16};
    let other=Edge{owner:owner+1,pc:edge.pc,next:edge.next,base:edge.base,address:edge.address,width:16};
    ready=match header::begin(ready,&other,&io){Began::Wait(s)=>s,_=>panic!("foreign")};
    let pending=Edge{owner,pc:0,next:0,base,address:0,width:0};
    ready=match header::begin(ready,&pending,&io){Began::Wait(s)=>s,_=>panic!("pending")};
    let h=match header::begin(ready,&edge,&io){Began::Started(h)=>h,_=>panic!("missing edge")};
    {let mut b=bus.borrow_mut();b.short_header=mode==Mode::HeaderCut;b.replace=mode==Mode::Replace;b.fail_receipt=mode==Mode::Flush;}
    let checkpoint=ex::checkpoint(h,&mut io,k);
    if mode==Mode::HeaderCut {assert!(checkpoint.is_none());assert_eq!(bus.borrow().input.len(),89);assert_eq!(*calls.borrow(),0);return;}
    let cut=checkpoint.unwrap();assert_eq!(bus.borrow().input.len(),88+k);
    let ct=wire.clone();
    let (result,_)=b::issued_worlds::trial::<_,_,_,TestHash,_,_>(cut,mode==Mode::Stop,live,private,wire,&mut io);
    let b=bus.borrow();
    let predicted=(256+bits as u32).to_be_bytes();
    assert_eq!(&b.input[88..88+k],&predicted[..k]);
    if mode==Mode::Stop {assert!(matches!(result,Outcome::Stopped));assert_eq!(*calls.borrow(),0);return;}
    assert_eq!(&b.input[92..92+ct.len()],ct);
    if mode==Mode::Replace {assert!(matches!(result,Outcome::Incomplete));assert_eq!(*calls.borrow(),0);return;}
    assert_eq!(*calls.borrow(),1);
    assert!(b::stopped_tester::verdict(&b.input,Some(88+k),bits,k));assert_eq!(b.input.len(),153+body.len());
    let returned=&b.output[before+52+4..];
    assert_eq!(&b.input[b.input.len()-36..],frame(&digest(returned)));
    if mode==Mode::Flush {assert!(matches!(result,Outcome::Incomplete));return;}
    let complete=match result {Outcome::Complete(s)=>s,_=>panic!("no delivery")};
    assert_eq!(complete.private.into_private_record(),[&[2][..],&ID,&[0],RETURN].concat());
}
fn main(){
    for bits in [0,1,255,256,8191] {for k in 0..=4 {run(bits,k,Mode::Success);run(bits,k,Mode::Stop);}}
    run(1,3,Mode::HeaderCut);run(255,3,Mode::Replace);run(256,4,Mode::Flush);
    println!("25 private deliveries; 25 stopped checkpoints; 1 short header; 1 mismatched read; 1 counted receipt with failed flush; 0 Nitro attestations");
}
