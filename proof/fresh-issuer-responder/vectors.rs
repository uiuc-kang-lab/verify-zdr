// External calls below exercise public control flow. Documents are deliberately
// invalid marker bytes; this fixture does not generate an accepted attestation.
use confined_boundary::{attestation_acceptance,attestation_path,composition::{Failure,Transport},
    effects::{Io,measured_prelude::{provision,respond,respond_observed}},
    handshake::{Crypto,Session,Endpoint},issuer::{Claim,Issuer,IssueEvent},nitro_client::{Authority,Initiator},
    preimage,provider::{Provider,Request},server::Primitives};
use vstd::prelude::{nat,Seq,Ghost};
use std::{cell::RefCell,rc::Rc};

fn digest(bytes:&[u8])->[u8;32]{
    let mut result=[0u8;32];
    for (i,&b) in bytes.iter().enumerate(){result[i%32]=result[i%32].wrapping_mul(31).wrapping_add(b);}
    result
}
struct Audit;
impl attestation_path::Primitives for Audit{
    fn sha384(_:Seq<u8>)->[u8;48]{unreachable!()}
    fn signature_valid(&self,_:Seq<u8>,_:[u8;48],_:Seq<u8>)->bool{unreachable!()}
    fn hash384(&self,_:&[u8])->Option<[u8;48]>{None}
    fn verify_signature(&self,_:&[u8],_:&[u8;48],_:&[u8])->bool{false}
}
impl attestation_acceptance::Primitives for Audit{
    fn sha256(_:Seq<u8>)->[u8;32]{unreachable!()} fn hash256(&self,b:&[u8])->[u8;32]{digest(b)}
}
impl Authority for Audit {
    fn trust_root()->Seq<u8>{unreachable!()} fn root(&self)->&[u8]{&[]} fn now(&self)->Option<u64>{None}
}
struct Flight(u8);
impl Transport for Flight{
    fn session(&self)->Session{unreachable!()}fn endpoint(&self)->Endpoint{unreachable!()}
    fn transcript(&self)->Seq<Seq<u8>>{unreachable!()}fn incoming(&self,_:Seq<u8>)->Option<Seq<u8>>{unreachable!()}
    fn outgoing(&self,_:Seq<u8>,_:Seq<u8>)->bool{unreachable!()} fn received(&self)->Seq<Seq<u8>>{unreachable!()}
    fn sent(&self)->Seq<Seq<u8>>{unreachable!()} fn open(&mut self,_:&[u8],_:&mut[u8])->Result<usize,Failure>{unreachable!()}
    fn seal(&mut self,_:&[u8],_:&mut[u8])->Result<usize,Failure>{unreachable!()}
}
impl Crypto for Flight{
    type Transport=Flight;
    fn session(&self)->Session{unreachable!()}fn endpoint(&self)->Endpoint{unreachable!()}
    fn transcript(&self)->Seq<Seq<u8>>{unreachable!()}fn stage(&self)->nat{unreachable!()}
    fn accepts(&self,_:Seq<u8>)->bool{unreachable!()}fn payload_length(&self,_:Seq<u8>)->nat{unreachable!()}
    fn emits(&self,_:Seq<u8>)->bool{unreachable!()}
    fn read(&mut self,x:&[u8])->Result<usize,Failure>{if x==[self.0;48]{Ok(0)}else{Err(Failure::Protocol)}}
    fn write_empty(&mut self,x:&mut[u8;48])->Result<usize,Failure>{x.fill(self.0);Ok(48)}
    fn into_transport(self)->Option<Flight>{Some(self)}
}
struct Noise;
impl Initiator for Noise{
    type Handshake=Flight;
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!()} fn sha256(x:&[u8])->[u8;32]{digest(x)}
    fn build_initiator(&mut self,_:&[u8;32],_:&[u8;32])->Option<Flight>{None}
}
type Log=Rc<RefCell<Vec<(u8,usize,u8)>>>;
struct Backend{key:u8,mode:u8,log:Log}
impl Primitives for Backend{
    type Private=u8; type Handshake=Flight;
    fn keypair(_:u8,_:[u8;32])->bool{unreachable!()} fn digest(_:Seq<u8>)->[u8;32]{unreachable!()}
    fn issued(_:Seq<u8>,_:[u8;32])->bool{unreachable!()} fn sha256(x:&[u8])->[u8;32]{digest(x)}
    fn generate(&mut self)->Option<(u8,[u8;32])>{
        self.log.borrow_mut().push((0,0,self.key));(self.mode!=1).then_some((self.key,[self.key;32]))
    }
    fn build_responder(&mut self,k:u8,p:&[u8;32],_:&[u8;32])->Option<Flight>{
        assert_eq!(*p,[k;32]);self.log.borrow_mut().push((1,0,k));(self.mode!=2).then_some(Flight(k))
    }
    fn evidence(&mut self,_:&[u8;32])->Option<Vec<u8>>{panic!("unrestricted issuance reached")}
}
struct Restricted{mode:u8,log:Log}
impl Issuer for Restricted{
    type Permit=Claim;
    fn activity(&self)->Seq<IssueEvent>{unreachable!()}fn digest(_:Seq<u8>)->[u8;32]{unreachable!()}
    fn authorized(_:Claim)->bool{unreachable!()}fn statement(p:&Claim)->Claim{*p}fn issued(_:Claim,_:Seq<u8>)->bool{unreachable!()}
    fn hash(x:&[u8])->[u8;32]{digest(x)}
    fn authorize(&mut self,c:&Claim)->Option<Claim>{
        self.log.borrow_mut().push((2,c.context,c.key[0]));(self.mode!=3).then_some(*c)
    }
    fn issue(&mut self,c:Claim)->Option<Vec<u8>>{
        self.log.borrow_mut().push((3,c.context,c.key[0]));
        match self.mode{4=>None,5=>Some(vec![]),6=>Some(vec![17;16385]),_=>Some(vec![0xff,c.key[0]])}
    }
}
#[derive(Clone)]
struct Wire{input:Vec<u8>,read:usize,output:Vec<u8>,cut:usize,flushes:usize,failed:usize}
impl Io for Wire{
    fn received(&self)->Seq<u8>{unreachable!()}fn observed(&self)->Seq<u8>{unreachable!()}
    fn read_exact(&mut self,d:&mut[u8])->bool{
        let n=d.len().min(self.input.len()-self.read);d[..n].copy_from_slice(&self.input[self.read..self.read+n]);self.read+=n;n==d.len()
    }
    fn write_all(&mut self,d:&[u8])->bool{let n=d.len().min(self.cut-self.output.len());self.output.extend_from_slice(&d[..n]);n==d.len()}
    fn flush(&mut self)->bool{self.flushes+=1;self.failed!=self.flushes}
}
fn trial(tracked:bool,key:u8,slot:usize,mode:u8,size:usize,cut:usize,failed:usize,foreign:bool)->(bool,Vec<u8>,Vec<(u8,usize,u8)>,usize,usize){
    let log=Rc::new(RefCell::new(vec![]));let nonce=[19;32];let mut fields=[[0;32];4];fields[3]=digest(&preimage::configuration(64,64));
    let setup=Provider::<Backend,Restricted,Audit,Noise>::new(Backend{key,mode,log:log.clone()},Restricted{mode,log:log.clone()},Audit,
        Request{context:slot,nonce,fields,req:64,rsp:64},Ghost::assume_new());
    let e=provision(setup,fields,64,64);let mut input=vec![0,0,0,32];input.extend(nonce);input.extend([0,0,0,48]);input.extend([if foreign{key+1}else{key};48]);input.truncate(size);
    let mut io=Wire{input,read:0,output:vec![],cut,flushes:0,failed};
    let ok=if tracked{respond_observed(e,&mut io).into_result().is_ok()}else{respond(e,&mut io).result.is_ok()};
    let history=log.borrow().clone();(ok,io.output,history,io.read,io.flushes)
}
fn main(){
    let mut compared=0;
    for (key,slot) in [(41,2),(41,7),(63,12)]{
        for (mode,size,cut,failed,foreign) in [(0,88,usize::MAX,0,false),(1,88,usize::MAX,0,false),(2,88,usize::MAX,0,false),
            (3,88,usize::MAX,0,false),(4,88,usize::MAX,0,false),(5,88,usize::MAX,0,false),(6,88,usize::MAX,0,false),
            (0,88,usize::MAX,1,false),(0,88,usize::MAX,2,false),(0,88,usize::MAX,0,true)] {
            let run=trial(true,key,slot,mode,size,cut,failed,foreign);
            assert_eq!(run,trial(false,key,slot,mode,size,cut,failed,foreign));
            assert_eq!(run.0,mode==0 && failed==0 && !foreign);
            let expected:Vec<_>=[(0,0,key),(1,0,key),(2,slot,key),(3,slot,key)].into_iter()
                .take(match mode{1=>1,2=>2,3=>3,_=>4}).collect();assert_eq!(run.2,expected);compared+=1;
        }
        for size in 0..=88{let a=trial(true,key,slot,0,size,usize::MAX,0,false);assert_eq!(a,trial(false,key,slot,0,size,usize::MAX,0,false));
            assert_eq!(a.0,size==88);assert_eq!(a.2.len(),if size<36{0}else{4});compared+=1;}
        let full=trial(true,key,slot,0,88,usize::MAX,0,false);assert_eq!(full.1.len(),234);
        for cut in 0..=full.1.len(){let a=trial(true,key,slot,0,88,cut,0,false);assert_eq!(a,trial(false,key,slot,0,88,cut,0,false));
            assert_eq!(a.1,full.1[..cut]);assert_eq!(a.0,cut==full.1.len());compared+=1;}
    }
    println!("{} paired ordinary and monitored prefix cases",compared);
}
