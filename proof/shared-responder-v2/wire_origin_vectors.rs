// The challenger holds the native Noise channels. The reducer only gets the
// typed output for the invoked port. The referee independently observes opens.
use confined_boundary::{length_dummy::{from_length,Role},noise_nk,offer,server};
use confined_tee::{channel::{self,EvidenceProvider,ServiceConfig},noise,policy::DeploymentIdentity};
use query_driver::Call;
use sha2::{Digest,Sha256};
use snow::{params::{CipherChoice,DHChoice,HashChoice},resolvers::{CryptoResolver,DefaultResolver},types::{Cipher,Dh,Hash,Random}};
use std::{cell::RefCell,collections::HashMap,rc::Rc};
use wire_origin::{Answer,Flight,IssuedOracle,Owner,Payload,Relay};

#[cfg(feature="issued-inputs")]
#[path="issued_inputs_vectors.rs"]
mod inputs;
#[cfg(feature="issued-outputs")]
#[path="issued_outputs_vectors.rs"]
mod outputs;
#[cfg(feature="issued-outputs")]
type Subject=issued_inputs::Adapter<issued_outputs::Replies<Game,outputs::Sink>>;
#[cfg(all(feature="issued-inputs",not(feature="issued-outputs")))]
type Subject=issued_inputs::Adapter<Game>;
#[cfg(not(feature="issued-inputs"))]
type Subject=Game;

struct Coins(u8);
impl Random for Coins {
    fn try_fill_bytes(&mut self,dst:&mut [u8])->Result<(),snow::Error> {
        dst.fill(self.0);self.0=self.0.wrapping_add(1);Ok(())
    }
}
impl CryptoResolver for Coins {
    fn resolve_rng(&self)->Option<Box<dyn Random>> {Some(Box::new(Coins(self.0)))}
    fn resolve_dh(&self,n:&DHChoice)->Option<Box<dyn Dh>> {DefaultResolver.resolve_dh(n)}
    fn resolve_hash(&self,n:&HashChoice)->Option<Box<dyn Hash>> {DefaultResolver.resolve_hash(n)}
    fn resolve_cipher(&self,n:&CipherChoice)->Option<Box<dyn Cipher>> {DefaultResolver.resolve_cipher(n)}
}
struct Marker {count:u8,refuse:bool}
impl EvidenceProvider for Marker {
    fn evidence(&mut self,binding:[u8;32])->Result<Vec<u8>,channel::Error> {
        self.count+=1;
        if self.refuse {return Err(channel::Error::Evidence);}
        let mut bytes=binding.to_vec();bytes.push(self.count);Ok(bytes)
    }
}
type Channel=noise_nk::Channel<noise::Primitives>;
struct Epoch {
    offer:Vec<u8>,binding:[u8;32],started:Option<server::Started<channel::NoiseHandshake>>,channel:Option<Channel>,
}
struct Client {first:Flight,pending:Option<noise_nk::Initiator<noise::Primitives>>,channel:Option<Channel>}
#[derive(Default)]
struct Audit {
    #[cfg(feature="issued-outputs")]
    protected:Vec<issued_outputs::Private>,
    calls:Vec<Call>,cursor_inputs:Vec<Option<usize>>,opens:Vec<(usize,Option<Vec<u8>>)>,delivered:Vec<Vec<u8>>}
struct Game {
    dummy:bool,repeat:bool,issuer:Marker,cursor:Option<usize>,epochs:HashMap<usize,Epoch>,
    clients:HashMap<(usize,usize),Client>,audit:Rc<RefCell<Audit>>,
}
fn packet(c:&mut Channel,bytes:&[u8],dummy:bool,role:Role)->Answer {
    let plain=if dummy {from_length(role,bytes.len())}else{bytes.to_vec()};
    let mut ct=vec![0;plain.len()+16];
    match c.seal_once(&plain,&mut ct) {Ok(n)=>{ct.truncate(n);Answer::Cipher(Rc::new(ct))},Err(_)=>Answer::Quiet}
}
fn open(c:&mut Channel,ct:&[u8])->Option<Vec<u8>> {
    let mut p=vec![0;ct.len().saturating_sub(16)];
    let n=c.open_once(ct,&mut p).ok()?;p.truncate(n);Some(p)
}
impl IssuedOracle for Game {
    fn call(&mut self,at:Call,arg:&Payload)->Answer {
        self.audit.borrow_mut().calls.push(at);
        let ctx=at.context; let slot=(ctx,at.session);
        match arg {
            Payload::Start=>Answer::Started,
            Payload::Issue(previous,ch)=>{
                assert_eq!(*previous,self.cursor);
                self.audit.borrow_mut().cursor_inputs.push(*previous);
                if ch[0]==0 {return Answer::Quiet;}
                self.cursor=Some(ctx);
                self.issuer.refuse=ch[0]==255;
                let cfg=ServiceConfig{max_request_bytes:256,max_response_bytes:256};
                let dep=DeploymentIdentity{executable:[11;32],model:[12;32],tokenizer:[13;32],configuration:cfg.digest()};
                let fields=[dep.executable,dep.model,dep.tokenizer,dep.configuration];
                let mut source=channel::server_primitives(&mut self.issuer,Box::new(Coins(16+9*ctx as u8))).unwrap();
                let Some(started)=server::start(&mut source,ch,&fields,256,256) else {return Answer::Refused};
                let mut bytes=vec![0;started.offer_length()];assert!(started.encode(&mut bytes));
                let parsed=offer::decode(&bytes).unwrap();
                let binding=channel::report_binding(ch,&parsed.key,&dep);
                assert_eq!(&parsed.evidence[..32],&binding);
                assert_eq!(parsed.evidence[32],self.issuer.count);
                self.epochs.insert(ctx,Epoch{offer:bytes.clone(),binding,started:Some(started),channel:None});
                Answer::Ready(bytes)
            }
            Payload::First=>{
                let epoch=&self.epochs[&ctx];let key=offer::decode(&epoch.offer).unwrap().key;
                let seed=if self.repeat {101}else{101+9*at.session as u8};
                let primitives=noise::Primitives::new(Box::new(Coins(seed))).unwrap();
                let mut first=[0;48];let pending=noise_nk::initiate(primitives,&key,&epoch.binding,&mut first).unwrap();
                self.clients.insert(slot,Client{first,pending:Some(pending),channel:None});Answer::First(first)
            }
            Payload::Peer(first)=>{
                let e=self.epochs.get_mut(&ctx).unwrap();let mut second=[0;48];
                let Some((channel,_,_))=e.started.take().unwrap().finish(first,&mut second) else {return Answer::Quiet};
                e.channel=Some(channel);
                // The fixture uses exact honest publications and separately generated peers.
                if self.clients.iter().any(|((c,_),a)|*c==ctx && a.first[..32]==first[..32]){
                    Answer::Protected(second)
                }else{Answer::External(second)}
            }
            Payload::Finish(second)=>{
                let c=self.clients.get_mut(&slot).unwrap();
                c.channel=noise_nk::finish_initiator(c.pending.take().unwrap(),second);
                if c.channel.is_some(){Answer::Finished}else{Answer::Quiet}
            }
            Payload::Request(p,original)=>packet(self.clients.get_mut(&slot).unwrap().channel.as_mut().unwrap(),p,self.dummy && !original,Role::Request),
            Payload::Receive(ct)=>{
                let p=open(self.epochs.get_mut(&ctx).unwrap().channel.as_mut().unwrap(),ct);
                self.audit.borrow_mut().opens.push((ctx,p));Answer::Quiet
            }
            Payload::Response(p,original)=>packet(self.epochs.get_mut(&ctx).unwrap().channel.as_mut().unwrap(),p,self.dummy && !original,Role::Response),
            Payload::Deliver(ct)=>{
                match open(self.clients.get_mut(&slot).unwrap().channel.as_mut().unwrap(),ct){
                    Some(p)=>{self.audit.borrow_mut().delivered.push(p);Answer::Receipt(Sha256::digest(ct).to_vec())},
                    None=>Answer::Quiet,
                }
            }
        }
    }
}
fn first(r:&mut Relay<Subject>,a:usize)->Flight {
    match r.traffic(a,Payload::First,None).unwrap().0 {Answer::First(f)=>f,_=>panic!()}
}
fn finish(r:&mut Relay<Subject>,ctx:usize,a:usize,f:Flight){
    let s=match r.traffic(ctx,Payload::Peer(f),None).unwrap().0 {Answer::Protected(s)=>s,_=>panic!()};
    assert!(matches!(r.traffic(a,Payload::Finish(s),None).unwrap().0,Answer::Finished));
}
fn send(r:&mut Relay<Subject>,a:usize,p:&[u8],keep:bool)->Vec<u8>{
    match r.traffic(a,Payload::Request(p.to_vec(),keep),None).unwrap().0 {Answer::Cipher(v)=>(*v).clone(),_=>panic!()}
}
fn receive(r:&mut Relay<Subject>,ctx:usize,ct:Vec<u8>)->Owner {
    let (out,owner)=r.traffic(ctx,Payload::Receive(ct),None).unwrap();assert!(matches!(out,Answer::Quiet));owner
}
fn fixture(dummy:bool,repeat:bool)->(Relay<Subject>,Rc<RefCell<Audit>>){
    let audit=Rc::new(RefCell::new(Audit::default()));
    let game=Game{dummy,repeat,issuer:Marker{count:0,refuse:false},cursor:None,epochs:HashMap::new(),
        clients:HashMap::new(),audit:audit.clone()};
    #[cfg(feature="issued-outputs")]
    let game=issued_outputs::Replies::new(game,outputs::Sink(audit.clone()));
    #[cfg(feature="issued-inputs")]
    let game=issued_inputs::Adapter::new(game);
    (Relay::new(game,5,6),audit)
}
fn run(dummy:bool,cross:bool,keep:bool)->usize {
    let (mut r,audit)=fixture(dummy,false);
    let (_,first_offer)=r.issue([1;32]).unwrap();let Answer::Ready(one)=first_offer else {panic!()};
    let a=r.enroll(0).unwrap();let f=first(&mut r,a);
    assert!(matches!(r.issue([255;32]).unwrap().1,Answer::Refused));
    assert!(matches!(r.issue([0;32]).unwrap().1,Answer::Quiet));
    let (_,next_offer)=r.issue([1;32]).unwrap();let Answer::Ready(two)=next_offer else {panic!()};
    assert_ne!(offer::decode(&one).unwrap().key,offer::decode(&two).unwrap().key);
    assert_eq!(audit.borrow().cursor_inputs,vec![None,Some(0),Some(1),Some(1)]);
    let b=r.enroll(3).unwrap();let g=first(&mut r,b);
    finish(&mut r,3,b,g); finish(&mut r,0,a,f);
    let msg=b"\x01sampleIDa request";let ca=send(&mut r,a,msg,keep);let cb=send(&mut r,b,msg,keep);
    assert_ne!(ca,cb);
    let count=audit.borrow().calls.len();
    assert!(r.traffic(0,Payload::Response(vec![9],true),Some(a)).is_none());
    assert_eq!(audit.borrow().calls.len(),count);
    let owner=receive(&mut r,0,if cross{cb.clone()}else{ca.clone()});
    let received=if dummy && !keep {from_length(Role::Request,msg.len())}else{msg.to_vec()};
    assert_eq!(audit.borrow().opens.last().unwrap().1,if cross{None}else{Some(received.clone())});
    assert_eq!(owner,if cross{Owner::Missing}else{Owner::One(a)});
    assert!(r.traffic(0,Payload::Receive(ca),None).is_none());
    assert_eq!(receive(&mut r,3,cb),Owner::One(b));
    assert_eq!(audit.borrow().opens.last().unwrap().1,Some(received));
    assert!(r.traffic(3,Payload::Response(vec![7],true),Some(a)).is_none());
    let body=b"\x02sampleID\x00response";
    let ct=match r.traffic(3,Payload::Response(body.to_vec(),keep),Some(b)).unwrap().0 {Answer::Cipher(v)=>v,_=>panic!()};
    let ack=match r.traffic(b,Payload::Deliver(ct.to_vec()),None).unwrap().0 {Answer::Receipt(v)=>v,_=>panic!()};
    assert_eq!(ack,Sha256::digest(ct.as_slice()).to_vec());
    let expected=if dummy && !keep{from_length(Role::Response,body.len())}else{body.to_vec()};
    assert_eq!(audit.borrow().delivered,[expected]);
    assert!(r.traffic(3,Payload::Response(body.to_vec(),keep),Some(b)).is_none());
    assert_eq!(r.traffic(0,Payload::Response(body.to_vec(),keep),Some(a)).is_some(),!cross);
    let count=audit.borrow().calls.len();count
}
fn ambiguous(dummy:bool,late:bool)->usize {
    let (mut r,audit)=fixture(dummy,true);r.issue([1;32]).unwrap();
    let a=r.enroll(0).unwrap();let b=r.enroll(0).unwrap();
    let f=first(&mut r,a);finish(&mut r,0,a,f);let ct=send(&mut r,a,b"\x01abcdefghduplicate",false);
    if !late{assert_eq!(first(&mut r,b),f);}
    assert_eq!(receive(&mut r,0,ct),if late{Owner::One(a)}else{Owner::Ambiguous});
    assert!(audit.borrow().opens[0].1.is_some());
    if late{assert_eq!(first(&mut r,b),f);}
    assert_eq!(r.traffic(0,Payload::Response(vec![0;10],false),Some(a)).is_some(),late);
    let count=audit.borrow().calls.len();count
}
fn external(dummy:bool)->usize {
    let (mut relay,audit)=fixture(dummy,false);
    let (_,Answer::Ready(bytes))=relay.issue([1;32]).unwrap() else {panic!()};
    let cfg=ServiceConfig{max_request_bytes:256,max_response_bytes:256};
    let dep=DeploymentIdentity{executable:[11;32],model:[12;32],tokenizer:[13;32],configuration:cfg.digest()};
    let key=offer::decode(&bytes).unwrap().key;
    let binding=channel::report_binding(&[1;32],&key,&dep);
    let mut first=[0;48];
    let primitives=noise::Primitives::new(Box::new(Coins(137))).unwrap();
    let pending=noise_nk::initiate(primitives,&key,&binding,&mut first).unwrap();
    let result=relay.traffic(0,Payload::Peer(first),None).unwrap().0;
    let Answer::External(second)=result else {panic!()};
    let peer=noise_nk::finish_initiator(pending,&second).unwrap();
    #[cfg(feature="issued-outputs")]
    outputs::external_wire(&audit,first,second,peer);
    #[cfg(not(feature="issued-outputs"))]
    drop(peer);
    assert!(relay.traffic(0,Payload::Receive(vec![0;16]),None).is_none());
    let count=audit.borrow().calls.len();count
}
fn main() {
    let mut calls=0;let mut runs=0;
    for dummy in [false,true] {
        calls+=external(dummy);runs+=1;
        for cross in [false,true] {for keep in [false,true]{calls+=run(dummy,cross,keep);runs+=1;}}
        for late in [false,true]{calls+=ambiguous(dummy,late);runs+=1;}
    }
    println!("{runs} Snow schedules, {calls} issued-game calls");
    #[cfg(feature="issued-outputs")]
    outputs::checks();
}
