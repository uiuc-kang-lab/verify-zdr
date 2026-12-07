// Ordinary pipe-free peers. The development marker is deliberately invalid.
// All request data, fixed Noise coins and expected results are public test inputs.
extern crate confined_boundary as b;
use b::{attestation_acceptance,attestation_path,bridge::{self,SharedHash},composition::Handler,
    effects::Io,issuer::{Claim,Issuer,IssueEvent},nitro_client::{self,Authority,Initiator},noise_nk::{self as nk,Primitives as _,Secret as _},
    preimage,provider::{Provider,Request},transparent_driver::{self as driver,End,Forward,Run,Stage},Completion};
use std::{cell::RefCell,collections::VecDeque,rc::Rc};
use vstd::prelude::{Ghost,Seq};
use snow::{params::{CipherChoice,DHChoice,HashChoice},resolvers::{CryptoResolver,DefaultResolver},
           types::{Cipher,Dh,Hash,Random}};
mod memory;
mod noise;

#[derive(Clone)]
struct Counter(u8);
impl Random for Counter {
    fn try_fill_bytes(&mut self,dst:&mut[u8])->Result<(),snow::Error>{
        assert_eq!(dst.len(),32);dst.fill(self.0);self.0+=1;Ok(())
    }
}
impl CryptoResolver for Counter {
    fn resolve_rng(&self)->Option<Box<dyn Random>>{Some(Box::new(self.clone()))}
    fn resolve_dh(&self,n:&DHChoice)->Option<Box<dyn Dh>>{DefaultResolver.resolve_dh(n)}
    fn resolve_hash(&self,n:&HashChoice)->Option<Box<dyn Hash>>{DefaultResolver.resolve_hash(n)}
    fn resolve_cipher(&self,n:&CipherChoice)->Option<Box<dyn Cipher>>{DefaultResolver.resolve_cipher(n)}
}
fn engine(seed:u8)->noise::Primitives{noise::Primitives::new(Box::new(Counter(seed))).unwrap()}
fn digest(bytes:&[u8])->[u8;32]{*engine(17).hash(bytes,&[]).bytes()}

// AUDIT_AND_RESTRICTED_ISSUER
struct HashChoiceOnly;
impl Initiator for HashChoiceOnly {
    type Handshake=nk::Handshake<noise::Primitives>;
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!()}
    fn sha256(bytes:&[u8])->[u8;32]{digest(bytes)}
    fn build_initiator(&mut self,_:&[u8;32],_:&[u8;32])->Option<Self::Handshake>{panic!("local client requested")}
}

const NONCE:[u8;32]=[9;32];
const ID:[u8;8]=[7;8];
const ASK:&[u8]=b"public reference";
const ANSWER:&[u8]=b"reference answer";
fn frame(bytes:&[u8])->Vec<u8>{[&(bytes.len() as u32).to_be_bytes()[..],bytes].concat()}
#[derive(Clone,Copy)]
enum Mode {Ordinary,NoAuthority,ShortFirst,ShortReceipt,Stop(Stage),Foreign,FailedResponseFlush}
struct ExampleHandler(Rc<RefCell<usize>>);
impl Handler for ExampleHandler {
    fn ready(&self)->bool{unreachable!()}
    fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)>{unreachable!()}
    fn allowed(&self,_:Seq<u8>,_:Seq<u8>,_:Completion)->bool{unreachable!()}
    fn invoke(&mut self,request:&[u8],out:&mut[u8])->Completion{
        assert_eq!(request,ASK);*self.0.borrow_mut()+=1;out[..ANSWER.len()].copy_from_slice(ANSWER);Completion::Complete(ANSWER.len())
    }
}
#[derive(Default)]
struct Trace {wire:Vec<u8>,read:usize,frames:usize,verified_answer:bool,marker_rejected:bool}
struct Peer {
    queued:VecDeque<u8>,current:Vec<u8>,trace:Rc<RefCell<Trace>>,mode:Mode,
    pending:Option<nk::Initiator<noise::Primitives>>,client:Option<nk::Channel<noise::Primitives>>,
}
impl Io for Peer {
    fn observed(&self)->Seq<u8>{unreachable!()} fn received(&self)->Seq<u8>{unreachable!()}
    fn read_exact(&mut self,buf:&mut[u8])->bool {
        let n=buf.len().min(self.queued.len());
        for byte in &mut buf[..n]{*byte=self.queued.pop_front().unwrap();}
        self.trace.borrow_mut().read+=n;n==buf.len()
    }
    fn write_all(&mut self,b:&[u8])->bool{self.trace.borrow_mut().wire.extend(b);self.current.extend(b);true}
    fn flush(&mut self)->bool {
        let output=std::mem::take(&mut self.current);
        let n=u32::from_be_bytes(output[..4].try_into().unwrap()) as usize;
        assert_eq!(n+4,output.len());let bytes=&output[4..];
        let mut log=self.trace.borrow_mut();log.frames+=1;
        match log.frames {
            1=>{
                let offer=b::offer::decode(bytes).unwrap();
                assert_eq!(offer.evidence,&[0xff,offer.key[0]]);
                assert!(b::attestation_parser::decode(offer.evidence).is_none());
                assert!(nitro_client::verify_claims(&Audit,offer.evidence).is_none());log.marker_rejected=true;
                let binding=digest(&preimage::binding(&NONCE,&offer.key,&digest(&preimage::deployment(&offer.deployment))));
                let mut first=[0u8;48];
                self.pending=Some(nk::initiate(engine(88),&offer.key,&binding,&mut first).unwrap());
                let mut next=frame(&first);
                if matches!(self.mode,Mode::ShortFirst){next.pop();}
                self.queued.extend(next);
            },
            2=>{
                let mut channel=nk::finish_initiator(self.pending.take().unwrap(),bytes).unwrap();
                let request=[&[1][..],&ID,ASK].concat();
                let mut cipher=vec![0;request.len()+16];
                assert_eq!(channel.seal_once(&request,&mut cipher).unwrap(),cipher.len());
                self.queued.extend(frame(&cipher));self.client=Some(channel);
            },
            3=>{
                let mut record=vec![0;bytes.len()-16];let client=self.client.as_mut().unwrap();
                assert_eq!(client.open_once(bytes,&mut record).unwrap(),record.len());
                assert_eq!(record,[&[2][..],&ID,&[0],ANSWER].concat());log.verified_answer=true;
                let mut receipt=frame(&digest(bytes));
                if matches!(self.mode,Mode::ShortReceipt){receipt.pop();}
                self.queued.extend(receipt);
                if matches!(self.mode,Mode::FailedResponseFlush){return false;}
            },
            _=>panic!("extra frame"),
        }
        true
    }
}
fn one(mode:Mode,owner:usize)->(usize,usize,usize,bool,bool) {
    let log=Rc::new(RefCell::new(vec![]));let calls=Rc::new(RefCell::new(0usize));
    let trace=Rc::new(RefCell::new(Trace::default()));let mut fields=[[0;32];4];
    fields[3]=digest(&preimage::configuration(64,64));
    let issuer=Restricted{mode:if matches!(mode,Mode::NoAuthority){3}else{0},log:log.clone()};
    let noise=b::noise::Noise::<_,SharedHash<HashChoiceOnly>>::new(engine(41));
    let provider=Provider::<_,_,_,HashChoiceOnly>::new(noise,issuer,Audit,
          Request{context:owner,nonce:[0;32],fields,req:64,rsp:64},Ghost::assume_new());
    let peer=Peer{queued:frame(&NONCE).into(),current:vec![],trace:trace.clone(),mode,pending:None,client:None};
    let port=bridge::enroll(provider,peer,ExampleHandler(calls.clone()));
    let foreign=matches!(mode,Mode::Foreign);let address=if foreign{owner+1}else{owner};
    let stop=match mode{Mode::Stop(s)=>Some(s),_=>None};
    let out=driver::run(port,address,&mut Forward::new(stop));
    match (&out,mode) {
        (Run::Foreign(_),Mode::Foreign)|(Run::End(End::Matched,..),Mode::Ordinary)
        |(Run::End(End::Refused(Stage::Challenge),..),Mode::NoAuthority)
        |(Run::End(End::Refused(Stage::First),..),Mode::ShortFirst)
        |(Run::End(End::Refused(Stage::Request),..),Mode::FailedResponseFlush)
        |(Run::End(End::Refused(Stage::Receipt),..),Mode::ShortReceipt)=>{},
        (Run::End(End::Stopped(s),..),Mode::Stop(w))=>assert!(*s==w),_=>panic!("wrong public outcome"),
    }
    let t=trace.borrow();let count=*calls.borrow();let activity=log.borrow();
    assert!(activity.iter().all(|e|e.1==owner));
    (t.frames,t.read,count,t.marker_rejected,t.verified_answer)
}
fn main(){
    let stop=|s|Mode::Stop(s);
    let cases=[
        (Mode::Foreign,(0,0,0,false,false)),(stop(Stage::Challenge),(0,0,0,false,false)),
        (Mode::NoAuthority,(0,36,0,false,false)),(stop(Stage::First),(1,36,0,true,false)),
        (Mode::ShortFirst,(1,87,0,true,false)),(stop(Stage::Request),(2,88,0,true,false)),
        (stop(Stage::Receipt),(3,117+ASK.len(),1,true,true)),
        (Mode::FailedResponseFlush,(3,117+ASK.len(),1,true,true)),
        (Mode::ShortReceipt,(3,152+ASK.len(),1,true,true)),(Mode::Ordinary,(3,153+ASK.len(),1,true,true))];
    for owner in [3,42] {for &(mode,want) in &cases {assert_eq!(one(mode,owner),want);}}
    println!("20 ordinary socket-free control cases; 2 complete receipt matches; 0 accepted attestations");
}
