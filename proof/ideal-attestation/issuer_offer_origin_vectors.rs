// Offline test CA, real COSE bytes and signatures, and an inert first-message Noise adapter.
use confined_boundary::{attestation_acceptance,attestation_path,composition::{Failure,Transport},handshake::Crypto,
    nitro_client::{Attested,Authority,Initiator},policy::Policy};
use issuer_offer_origin::{issuer_offer_origin::{self as origin,Check},packet_environment::{self as pe,arguments::Arguments,PacketPort},
    packet_reduction::Sealed,public_context::{Challenges,Claim,Issuer,Journal,Mode}};
use query_driver::{Address,Call,Input};
use vstd::prelude::{Seq,nat};
use confined_boundary::handshake::{Session,Endpoint};
use std::{fs,io::Write,path::{Path,PathBuf},process::{Command,Stdio}};


fn hex(a:&[u8])->String{a.iter().map(|b|format!("{b:02x}")).collect()}
fn hash<const N:usize>(data:&[u8])->[u8;N]{
    let mut child=Command::new(if N==32{"sha256sum"}else{"sha384sum"}).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(data).unwrap();
    let out=child.wait_with_output().unwrap();assert!(out.status.success());
    let s=std::str::from_utf8(&out.stdout).unwrap();std::array::from_fn(|i|u8::from_str_radix(&s[2*i..2*i+2],16).unwrap())
}
struct LocalAuthority{root:Vec<u8>,adapter:PathBuf}
impl attestation_path::Primitives for LocalAuthority{
    fn sha384(_:Seq<u8>)->[u8;48]{unreachable!()} fn signature_valid(&self,_:Seq<u8>,_:[u8;48],_:Seq<u8>)->bool{unreachable!()}
    fn hash384(&self,b:&[u8])->Option<[u8;48]>{Some(hash(b))}
    fn verify_signature(&self,p:&[u8],d:&[u8;48],s:&[u8])->bool{
        Command::new("python3").arg(&self.adapter).arg("verify").args([hex(p),hex(d),hex(s)]).status().unwrap().success()
    }
}
impl attestation_acceptance::Primitives for LocalAuthority{fn sha256(_:Seq<u8>)->[u8;32]{unreachable!()}fn hash256(&self,b:&[u8])->[u8;32]{hash(b)}}
impl Authority for LocalAuthority{fn trust_root()->Seq<u8>{unreachable!()}fn root(&self)->&[u8]{&self.root}fn now(&self)->Option<u64>{Some(1_790_000_000)}}
struct First;
impl Transport for First{
    fn session(&self)->Session{unreachable!()} fn endpoint(&self)->Endpoint{unreachable!()} fn transcript(&self)->Seq<Seq<u8>>{unreachable!()}
    fn incoming(&self,_:Seq<u8>)->Option<Seq<u8>>{unreachable!()} fn outgoing(&self,_:Seq<u8>,_:Seq<u8>)->bool{unreachable!()}
    fn received(&self)->Seq<Seq<u8>>{unreachable!()} fn sent(&self)->Seq<Seq<u8>>{unreachable!()}
    fn open(&mut self,_:&[u8],_:&mut[u8])->Result<usize,Failure>{unreachable!()}
    fn seal(&mut self,_:&[u8],_:&mut[u8])->Result<usize,Failure>{unreachable!()}
}
impl Crypto for First{
    fn session(&self)->Session{unreachable!()} fn endpoint(&self)->Endpoint{unreachable!()} fn transcript(&self)->Seq<Seq<u8>>{unreachable!()}
    fn stage(&self)->nat{unreachable!()} fn accepts(&self,_:Seq<u8>)->bool{unreachable!()}
    fn payload_length(&self,_:Seq<u8>)->nat{unreachable!()} fn emits(&self,_:Seq<u8>)->bool{unreachable!()}
    type Transport=First;
    fn write_empty(&mut self,b:&mut[u8;48])->Result<usize,Failure>{b.fill(15);Ok(48)}
    fn read(&mut self,_:&[u8])->Result<usize,Failure>{unreachable!()}
    fn into_transport(self)->Option<First>{unreachable!()}
}
struct Noise;
impl Initiator for Noise{
    type Handshake=First;
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!()}
    fn sha256(b:&[u8])->[u8;32]{hash(b)}
    fn build_initiator(&mut self,_:&[u8;32],_:&[u8;32])->Option<First>{Some(First)}
}
struct Scoped{key:[u8;32],wire:Vec<u8>,denied:bool,calls:usize}
impl Issuer for Scoped{
    type Permit=Claim;
    fn activity(&self)->Seq<issuer_offer_origin::public_context::IssueEvent>{unreachable!()}
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!()} fn authorized(_:Claim)->bool{unreachable!()}
    fn statement(c:&Claim)->Claim{*c} fn issued(_:Claim,_:Seq<u8>)->bool{unreachable!()}
    fn hash(b:&[u8])->[u8;32]{hash(b)}
    fn authorize(&mut self,c:&Claim)->Option<Claim>{
        (c.challenge==[3;32] && c.key==self.key && c.request==257 && c.response==4098
            && c.deployment.iter().flatten().copied().eq(self.wire[36..164].iter().copied()) && !self.denied).then_some(*c)
    }
    fn issue(&mut self,_:Claim)->Option<Vec<u8>>{self.calls+=1;Some(self.wire[176..].to_vec())}
}
struct Port;
impl PacketPort for Port{
    type State=u64;
    fn state(&self)->u64{unreachable!()} fn invocations(&self)->Seq<pe::Wire>{unreachable!()}
    fn game()->pe::PacketOracle<u64,u64>{unreachable!()}
    fn invoke(&mut self,call:Call,_:Address,args:Arguments,_:u64)->Option<Vec<u8>>{
        match(call.channel,args){
            (Input::Start,Arguments::Unit)=>Some(vec![2]),
            (Input::Context,Arguments::Unit)=>Some(vec![if call.context==0{35}else{47};32]),
            (Input::Prologue,Arguments::Prologue(_,n,o))=>{
                let mut r=(n.len() as u32).to_be_bytes().to_vec();r.extend(&n);
                r.extend((o.len() as u32).to_be_bytes());r.extend(&o);Some(r)
            }
            _=>unreachable!()
        }
    }
}
fn main(){
    let args:Vec<_>=std::env::args_os().collect();let path=Path::new(&args[1]);let get=|s|fs::read(path.join(s)).unwrap();
    let current=get("current");let prior=get("prior");let reissued=get("reissued");
    assert_ne!(current,reissued);assert_eq!(&current[..172],&reissued[..172]);
    let fields:[[u8;32];4]=std::array::from_fn(|i|current[36+32*i..68+32*i].try_into().unwrap());
    let mut ledger=origin::Ledger::new();ledger.cover(&get("leaf-point"));let mut book=Challenges::new();let (mut d,mut q)=pe::start(10,1);let mut p=Sealed::new(Port,vec![7;20]);
    for name in ["prior enrollment","current","equivalent reissue","prior on repeated challenge","wrong key","wrong limit","signature","stale","issuer denial"]{
        let source=if name=="prior enrollment"{&prior}else{&current};
        let key=source[4..36].try_into().unwrap();
        let mut received=match name{"equivalent reissue"=>reissued.clone(),"prior on repeated challenge"=>prior.clone(),
            "stale"=>get("stale"),_=>source.clone()};
        match name{"wrong key"=>received[4]^=1,"wrong limit"=>received[167]^=3,"signature"=>*received.last_mut().unwrap()^=3,_=>{}}
        let mut issuer=Scoped{key,wire:source.clone(),denied:name=="issuer denial",calls:0};
        let mode=if name=="prior enrollment"{Mode::Fresh}else{Mode::Next};
        let mut j=Journal::begin(&d,&q,&p);let mut first=[0;48];
        let m=get("measurement");let policy=Policy{platform:b"aws-nitro-enclaves-v1",measurement:&m,deployment:&fields};
        let authority=|| LocalAuthority{root:get("root"),adapter:PathBuf::from(&args[2])};
        let mut attested=Attested{authority:authority(),noise:Noise};
        // All repeats use the same genuine challenge. No private production-state observation is used.
        let r=origin::check(&mut issuer,&mut book,&mut d,&mut q,&mut p,&mut j,&[3;32],mode,policy,257,4098,
            &received,&mut attested,&mut first,&mut ledger,&authority());
        match (name,r){
            ("issuer denial",Check::NoReady(_))=>{assert_eq!(issuer.calls,0);println!("{name}: no issued offer");}
            ("wrong key"|"wrong limit"|"signature"|"stale",Check::Refused(o))=>{assert_eq!(o.bytes,*source);println!("{name}: refused");}
            ("prior enrollment"|"current"|"equivalent reissue"|"prior on repeated challenge",Check::Approved(o,_a,_))=>{
                assert_eq!(issuer.calls,1);assert_eq!(o.bytes,*source);assert_eq!(first,[15;48]);assert_eq!((o.claim.request,o.claim.response),(257,4098));
                if name=="prior on repeated challenge"{assert_ne!(&received[4..36],&o.claim.key);}else{assert_eq!(&received[4..36],&o.claim.key);}
                println!("{name}: approved");
            }
            _=>panic!("unexpected outcome for {name}")
        }
    }
}
