// The test evidence callback supplies a binding and an explicit profile. All
// accepted packet bytes are compared against the ordinary checked Noise client.
use approved_first::{Admission,Clients};
use confined_boundary::{client::{self,Primitives as ClientOps},noise_nk,offer,policy,server};
use confined_tee::{channel::{self,EvidenceProvider,EvidenceVerifier,ServiceConfig},noise,
                   policy::{SecurityProfile,TcbStatus,VerifiedEvidence}};
use issued_inputs::{Cursor,Fields,Submission};
use issued_outputs::{Issued,Packet,RawPort,Reply,Setup,Status};
use public_external::{application_lane::Digest as ModelDigest,PublicModel};
use query_driver::{Address,Input};
use run_custody::Profile;
use sha2::{Digest,Sha256};
use snow::{params::{CipherChoice,DHChoice,HashChoice},resolvers::{CryptoResolver,DefaultResolver},types::{Cipher,Dh,Hash,Random}};
use std::{cell::RefCell,rc::Rc};
use wire_origin::{Answer,Payload};

fn frame(b:&[u8])->Vec<u8>{[(b.len() as u32).to_be_bytes().as_slice(),b].concat()}
struct HashModel;
impl ModelDigest for HashModel{fn digest(b:&[u8])->[u8;32]{Sha256::digest(b).into()}}
#[derive(Clone,Copy,PartialEq,Debug)]
enum Mode { Good,Unauthenticated,Debug,Measurement,Platform,Boundary,Tcb,Binding,Build }
struct Check {mode:Mode,seed:u8,verifications:usize,builds:usize}
impl Check {fn new(mode:Mode,seed:u8)->Self{Self{mode,seed,verifications:0,builds:0}}}
impl EvidenceVerifier for Check{
    fn verify(&mut self,e:&[u8])->Result<VerifiedEvidence,channel::Error>{
        self.verifications+=1;
        if self.mode==Mode::Unauthenticated || e.len()<33 {return Err(channel::Error::Evidence);}
        let mut binding:[u8;32]=e[..32].try_into().unwrap();
        if self.mode==Mode::Binding{binding[29]^=1;}
        Ok(VerifiedEvidence{profile:SecurityProfile{
            platform:match self.mode{Mode::Platform=>"foreign",Mode::Boundary=>"local-verified-tee",_=>"aws-nitro-enclaves-v1"}.into(),
            measurement:if self.mode==Mode::Measurement{vec![6]}else{vec![7]},
            debug:self.mode==Mode::Debug,application_enclave:self.mode!=Mode::Boundary,
            tcb_status:match self.mode{Mode::Tcb=>TcbStatus::Revoked,Mode::Boundary=>TcbStatus::UpToDate,_=>TcbStatus::AwsManaged},
        },report_data:binding})
    }
}
impl ClientOps for Check {
    type Handshake=channel::NoiseHandshake;
    fn sha256(b:&[u8])->[u8;32]{Sha256::digest(b).into()}
    fn verify_evidence(&mut self,b:&[u8])->Option<client::Claims>{
        let seed=self.seed;
        channel::client_primitives(self,Box::new(Coins(seed))).verify_evidence(b)
    }
    fn build_initiator(&mut self,k:&[u8;32],b:&[u8;32])->Option<Self::Handshake>{
        self.builds+=1;
        if self.mode==Mode::Build{return None;}
        let seed=self.seed;
        channel::client_primitives(self,Box::new(Coins(seed))).build_initiator(k,b)
    }
}
fn policy(d:&[[u8;32];4])->policy::Policy<'_>{
    policy::Policy{platform:b"aws-nitro-enclaves-v1",measurement:&[7],deployment:d}
}
struct Epoch{
    nonce:[u8;32],offer:Vec<u8>,binding:[u8;32],server:Option<server::Started<channel::NoiseHandshake>>,
}
fn make_epoch(n:u8,seed:u8,d:&[[u8;32];4])->Epoch{
    let nonce=[n;32];
    let mut m=Marker{count:1,refuse:false};
    let mut p=channel::server_primitives(&mut m,Box::new(Coins(seed))).unwrap();
    let server=server::start(&mut p,&nonce,d,256,256).unwrap();
    let mut offer=vec![0;server.offer_length()];
    assert!(server.encode(&mut offer));
    let binding=offer::decode(&offer).unwrap().evidence[..32].try_into().unwrap();
    Epoch{nonce,offer,binding,server:Some(server)}
}
type Transport=noise_nk::Channel<noise::Primitives>;
#[derive(Default)]
struct Observed {first:Vec<(usize,usize)>,channels:Vec<(usize,Transport)>}
struct Game{epochs:Vec<Epoch>,audit:Rc<RefCell<Observed>>,silent:bool,fault:bool}
fn coins(id:usize)->u8{(100+id) as u8}
impl RawPort for Game{
    fn exchange(&mut self,arg:&Submission<'_>)->Option<Reply>{
        Some(match (arg.port,arg.address,arg.fields){
            (Input::Start,Address::Root,Fields::Unit)=>Reply::Start(Setup{hash_key:vec![],profile:vec![],anchor:vec![]},Cursor::Genesis),
            (Input::Context,Address::Context(i),Fields::Issue(cursor,ch))=>{
                let e=&self.epochs[i as usize-1];
                assert_eq!(*ch,e.nonce);
                assert_eq!(cursor,if i==1{Cursor::Genesis}else{Cursor::NextResponder(i-1)});
                Reply::Context(Cursor::NextResponder(i),Issued::Ready(frame(ch),frame(&e.offer)))
            }
            (Input::InitiatorFirst,Address::Session(c,a),Fields::Unit)=>{
                let (ctx,id)=(c as usize-1,a as usize-1);
                self.audit.borrow_mut().first.push((ctx,id));
                if self.silent{return None;}
                let e=&self.epochs[ctx];
                let key=offer::decode(&e.offer).unwrap().key;
                let mut f=[0;48];
                let p=noise::Primitives::new(Box::new(Coins(coins(id)))).unwrap();
                noise_nk::initiate(p,&key,&e.binding,&mut f).unwrap();
                let mut p=Packet{point:f[..32].try_into().unwrap(),tag:f[32..].to_vec(),frame:frame(&f)};
                if self.fault{p.frame[0]^=1;}
                Reply::First(p)
            }
            (Input::ResponderFlight,Address::Session(c,1),Fields::Peer(k,t))=>{
                let ctx=c as usize-1;
                let first:[u8;48]=[k,t].concat().try_into().unwrap();
                let mut f=[0;48];
                let (channel,_,_)=self.epochs[ctx].server.take().unwrap().finish(&first,&mut f).unwrap();
                self.audit.borrow_mut().channels.push((ctx,channel));
                Reply::Second(Packet{point:f[..32].try_into().unwrap(),tag:f[32..].to_vec(),frame:frame(&f)},Status::Ok)
            }
            _=>panic!("unexpected game call"),
        })
    }
}
type Selected<'m,'w>=Profile<'m,'w,channel::ServerPrimitives<'static,Marker>,HashModel>;
type Subject<'p,'m,'w>=Clients<'p,Check,Game,Selected<'m,'w>>;
fn ask(s:&mut Subject<'_,'_,'_>,n:u8)->Vec<u8>{
    let Some((_,Answer::Ready(b)))=s.issue([n;32]) else{panic!()};
    b
}
fn alternate(b:&[u8])->Vec<u8>{
    let mut o=offer::decode(b).unwrap();
    let mut other=o.evidence.to_vec();other.extend_from_slice(b"second envelope");
    o.evidence=&other;
    let mut out=vec![0;offer::HEADER+other.len()];assert!(offer::encode(&mut out,o));out
}
fn reach<'p>(s:&mut Subject<'p,'_,'_>,d:&'p [[u8;32];4],nonce:[u8;32],b:&[u8],mode:Mode,want:Admission){
    let seed=match want {Admission::Enrolled(id)=>coins(id),_=>41};
    let expected_policy=||{
        let mut p=policy(d);
        if mode==Mode::Boundary{p.platform=b"local-verified-tee";}
        p
    };
    let mut gate=Check::new(mode,seed);
    let decision=s.approve(&mut gate,expected_policy(),&nonce,b).0;
    assert_eq!(decision,want,"{mode:?}");
    let mut reference=Check::new(mode,seed);
    let mut f=[0;48];
    let out=client::approve(&mut reference,expected_policy(),&nonce,b,&mut f);
    assert_eq!(gate.verifications,reference.verifications);
    assert_eq!(gate.builds,reference.builds);
    assert_eq!(out.is_some(),!matches!(want,Admission::Rejected|Admission::BuildFailed));
}
fn session(s:&mut Subject<'_,'_,'_>,ctx:usize,id:usize,nonce:[u8;32],b:&[u8],d:&[[u8;32];4],audit:&Rc<RefCell<Observed>>){
    let mut first=[0;48];
    let ordinary=client::approve(&mut Check::new(Mode::Good,coins(id)),policy(d),&nonce,b,&mut first).unwrap();
    assert!(matches!(s.first(id),Some(Answer::First(f)) if f==first));
    assert!(s.first(id).is_none());
    let (Some((Answer::Protected(second),_)),None)=s.forward(ctx,Payload::Peer(first),None) else{panic!()};
    let established=ordinary.finish(&second).unwrap();
    let body=b"actual checked request";
    let mut record=vec![0;9+body.len()];let mut wire=vec![0;record.len()+16];
    let (_,n)=established.request(b"local-id",body,&mut record,&mut wire).unwrap();
    assert_eq!(n,wire.len());
    let mut got=vec![0;record.len()];
    let mut view=audit.borrow_mut();
    let channel=&mut view.channels.iter_mut().find(|(c,_)|*c==ctx).unwrap().1;
    assert_eq!(channel.open_once(&wire,&mut got).unwrap(),record.len());
    assert_eq!(got,[b"\x01local-id".as_slice(),body].concat());
}
fn main(){
    let weights=std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let sha:[u8;32]=Sha256::digest(&weights).into();
    let model=PublicModel::<HashModel>::checked(&weights,sha).unwrap();
    let config=ServiceConfig{max_request_bytes:256,max_response_bytes:256}.digest();
    let d=[[11;32],sha,[13;32],config];
    let a=make_epoch(23,42,&d);
    let foreign=make_epoch(23,65,&d);
    let audit=Rc::new(RefCell::new(Observed::default()));
    let mut other=d;other[2][0]^=1;
    let mut s=Clients::new(Game{epochs:vec![a,make_epoch(24,52,&d),make_epoch(24,52,&d)],
        audit:audit.clone(),silent:false,fault:false},Selected::new(d,&model),3,2);
    use Admission::*;
    reach(&mut s,&d,[23;32],&foreign.offer,Mode::Good,Unmatched);
    let a=ask(&mut s,23);
    let b=ask(&mut s,24);
    let alt=alternate(&b);
    for mode in [Mode::Unauthenticated,Mode::Debug,Mode::Measurement,Mode::Platform,Mode::Boundary,Mode::Tcb,Mode::Binding]{
        reach(&mut s,&d,[23;32],&a,mode,Rejected);
    }
    reach(&mut s,&other,[23;32],&a,Mode::Good,Rejected);
    reach(&mut s,&d,[24;32],&a,Mode::Good,Rejected);
    for offset in [0,132,164]{
        let mut bad=a.clone();bad[offset]^=0x80;
        reach(&mut s,&d,[23;32],&bad,Mode::Good,Rejected);
    }
    reach(&mut s,&d,[23;32],&a,Mode::Build,BuildFailed);
    assert!(s.first(0).is_none());
    assert!(matches!(s.forward(0,Payload::First,None),(None,None)));
    reach(&mut s,&d,[24;32],&alt,Mode::Good,Enrolled(0));
    reach(&mut s,&d,[23;32],&a,Mode::Good,Enrolled(1));
    reach(&mut s,&d,[23;32],&a,Mode::Good,Unavailable);
    assert_eq!(ask(&mut s,24),b);
    reach(&mut s,&d,[24;32],&alt,Mode::Good,Ambiguous);
    assert!(audit.borrow().first.is_empty());
    session(&mut s,0,1,[23;32],&a,&d,&audit);
    session(&mut s,1,0,[24;32],&alt,&d,&audit);
    assert_eq!(audit.borrow().first,[(0,1),(1,0)]);
    for fault in [false,true]{
        let audit=Rc::new(RefCell::new(Observed::default()));
        let mut s=Clients::new(Game{epochs:vec![make_epoch(17,63,&d)],audit:audit.clone(),silent:!fault,fault},
            Selected::new(d,&model),1,2);
        let body=ask(&mut s,17);
        reach(&mut s,&d,[17;32],&body,Mode::Good,Enrolled(0));
        assert!(match (s.first(0),fault){(Some(Answer::Fault),true)|(Some(Answer::Quiet),false)=>true,_=>false});
        assert!(s.first(0).is_none());
        assert_eq!(audit.borrow().first,[(0,0)]);
        if fault{reach(&mut s,&d,[17;32],&body,Mode::Good,Unavailable);}
    }
    println!("two interleaved native handshakes and opened requests, 12 policy and evidence rejections, origin, budget, silence and fault schedules");
}
