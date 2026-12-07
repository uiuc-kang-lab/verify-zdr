// Only synthetic test credentials are used in this fixture.
use confined_boundary::{composition::Handler, effects::{Io,measured_prelude::{self as measured,owned}},
    handshake::Session, noise_nk as nk, server, Completion};
use external_continuation::{Assignment,BranchReply,MissCut,Scheduler,Position};
use external_continuation::application_frame::{Transfer,ReadStatus,WriteStatus};
use external_continuation::application_lane::{Digest,Side,Stage};
use external_continuation::flight_sessions::{In,Out,TrafficOracle,Publication};
use external_continuation::flight_sessions::first_read_pool::flight_stream::{Transfer as FirstTransfer,
  flight_history::{FirstFlight,PublicProjection,HandshakeOracle,query_driver::{Call,Command,Input,Action,Feedback}}};
use std::collections::VecDeque;

#[derive(Clone,Copy)] struct Secret([u8;32]);
impl nk::Secret for Secret { fn bytes(&self)->&[u8;32] {&self.0} }
struct Toy { seed:u8, check_keys:bool }
impl Toy { fn local(seed:u8)->Self { Self{seed,check_keys:false} } }
impl nk::Primitives for Toy {
    type Secret=Secret;
    fn import(&mut self,b:&[u8;32])->Secret {Secret(*b)}
    fn generate(&mut self)->Option<Secret> {Some(Secret([self.seed;32]))}
    fn hash(&mut self,left:&[u8],right:&[u8])->Secret {
        let mut x=[0x44u8;32];
        for (i,b) in left.iter().chain(right).enumerate(){x[i%32]=x[i%32].wrapping_mul(19).wrapping_add(*b);}
        Secret(x)
    }
    fn public(&mut self,s:&Secret)->[u8;32] {s.0}
    fn dh(&mut self,_s:&Secret,_p:&[u8;32])->Option<Secret>{Some(Secret([0x37;32]))}
    fn seal(&mut self,k:&Secret,n:u64,ad:&[u8],p:&[u8],out:&mut[u8])->usize {
        if self.check_keys {assert_eq!(k.0,[0x62;32]);assert!(ad.is_empty());assert_eq!(n,0);}
        out[..p.len()].copy_from_slice(p);out[p.len()..p.len()+16].fill(0xac);p.len()+16
    }
    fn open(&mut self,k:&Secret,n:u64,ad:&[u8],c:&[u8],p:&mut[u8])->Option<usize> {
        if self.check_keys {assert_eq!(k.0,[0x51;32]);assert!(ad.is_empty());assert_eq!(n,0);}
        let n=c.len().checked_sub(16)?;
        if c[n..] != [0xac;16]{ return None; }
        p[..n].copy_from_slice(&c[..n]);Some(n)
    }
    fn wipe(&mut self,out:&mut[u8]){out.fill(0);}
}
struct Provider;
impl server::Primitives for Provider {
    type Private=Secret; type Handshake=nk::Handshake<Toy>;
    fn generate(&mut self)->Option<(Secret,[u8;32])>{Some((Secret([0x74;32]),[0x74;32]))}
    fn sha256(_:&[u8])->[u8;32]{[0x44;32]}
    fn build_responder(&mut self,private:Secret,_:&[u8;32],b:&[u8;32])->Option<Self::Handshake>{
        Some(nk::Handshake::responder(Toy::local(0x25),private,b))
    }
    fn evidence(&mut self,b:&[u8;32])->Option<Vec<u8>>{Some(b.to_vec())}
}
struct Function;
impl Handler for Function {
    fn invoke(&mut self,request:&[u8],out:&mut[u8])->Completion {
        assert_eq!(request,b"registered");out[..4].copy_from_slice(b"mine");Completion::Complete(4)
    }
}
fn frame(data:&[u8])->Vec<u8>{[(data.len() as u32).to_be_bytes().as_slice(),data].concat()}
struct Network {
    input:VecDeque<u8>, written:Vec<u8>, peer:Option<owned::Peer<Toy>>, pending:Option<owned::Pending<Toy>>,
    ticket:Option<owned::Ticket<Toy>>, first:[u8;48], second:[u8;48], session:Session,
}
impl Io for Network {
    fn read_exact(&mut self,b:&mut[u8])->bool {
        for p in b {let Some(v)=self.input.pop_front() else {return false};*p=v;} true
    }
    fn write_all(&mut self,b:&[u8])->bool{self.written.extend(b);true}
    fn flush(&mut self)->bool{
        let encoded=std::mem::take(&mut self.written);let m=&encoded[4..];
        if let Some(p)=self.peer.take(){
            assert_eq!(&m[..4],b"ZTO1");self.session.key.copy_from_slice(&m[4..36]);self.session.binding.copy_from_slice(&m[176..]);
            self.pending=owned::begin(p,self.session.key,self.session.binding,&mut self.first);
            self.input.extend(frame(&self.first));
        } else {self.second.copy_from_slice(m);
            self.ticket=owned::register(self.pending.take().unwrap(),self.second,*b"owner-id",b"registered");}
        true
    }
}
fn grant()->(owned::ExternalGrant,[u8;48],[u8;48],Session,Vec<u8>) {
    let mut roster=owned::Roster::new(vec![false,true]);
    let ep=measured::provision(Provider,[[0x44;32];4],64,64);
    let (service,peer)=owned::enroll(&mut roster,1,ep,Toy::local(0x19),Function).unwrap();
    let mut io=Network{input:frame(&[0x48;32]).into(),written:vec![],peer:Some(peer),pending:None,ticket:None,
        first:[0;48],second:[0;48],session:Session{key:[0;32],binding:[0;32]}};
    let mut ready=owned::connect(service,&mut io).result.unwrap();
    let t=io.ticket.take().unwrap();let wire=t.ciphertext().to_vec();
    (owned::external_grant(&mut ready,t,&wire).unwrap(),io.first,io.second,io.session,wire)
}
fn packet(f:[u8;48])->FirstFlight {FirstFlight{key:f[..32].try_into().unwrap(),tag:f[32..].try_into().unwrap()}}
struct Game { first:FirstFlight,second:FirstFlight,exposed:bool }
impl HandshakeOracle for Game {
    type Reply=BranchReply;
    fn first(&mut self,_:Call)->Option<FirstFlight>{Some(self.first)}
    fn respond(&mut self,c:Call,_:FirstFlight)->Option<BranchReply>{
        assert_eq!(c.context,1);
        Some(if self.exposed{BranchReply::Released(self.second,[0x51;32],[0x62;32])}else{BranchReply::Packet(self.second)})
    }
}
impl TrafficOracle for Game {fn apply(&mut self,_:Call,_:In)->Out{panic!("external traffic reached an honest-game port")}}
struct Identity;impl PublicProjection for Identity {fn project(x:[u8;32])->[u8;32]{x}}
struct Hash;impl Digest for Hash {fn digest(b:&[u8])->[u8;32]{let mut x=[0u8;32]; for (i,v) in b.iter().enumerate(){x[i%32]^=v;} x}}
type SchedulerType=Scheduler<Game,Identity,Hash>;
fn open(s:&mut SchedulerType,p:Input,id:usize){
    assert!(matches!(s.setup(Command::Ask(p,id)),Action::Forward(_)));
    assert_eq!(s.setup(Command::Feedback(p,id,Feedback::Output)),Action::Recorded);
}
#[derive(Clone,Copy,PartialEq)]
enum Case { Good, Hit, NoKeys, Early, Failed, Owner, Attempt, Binding, First, Second, Wire, InvalidTag, ResponseFlush, Receipt }
fn run(case:Case){
    let (g,mut first,mut second,mut session,mut wire)=grant();
    if case==Case::Binding{session.binding[3]^=1;}
    if case==Case::First{first[37]^=1;}
    if case==Case::Second{second[1]^=1;}
    let game=Game{first:packet(first),second:packet(second),exposed:case!=Case::NoKeys};
    let mut s=SchedulerType::new(game,2,2);
    open(&mut s,Input::Start,0);
    for i in 0..2 {assert_eq!(s.setup(Command::Epoch),Action::Enrolled(i));open(&mut s,Input::Context,i);open(&mut s,Input::Prologue,i);}
    assert_eq!(s.setup(Command::Attempt(0)),Action::Enrolled(0));
    assert!(matches!(s.initiate(0),Publication::Started(_,_)));
    if case==Case::Hit {
        assert_eq!(s.setup(Command::Attempt(1)),Action::Enrolled(1));
        assert!(matches!(s.initiate(1),Publication::Started(_,_)));
    }
    assert!(s.open_responder(1));
    assert!(s.read_first(1,FirstTransfer::Progress(&48u32.to_be_bytes())));
    assert!(s.read_first(1,FirstTransfer::Progress(&first[..15])));
    assert!(s.read_first(1,FirstTransfer::Progress(&first[15..])));
    let who=owned::Label{client:if case==Case::Owner{0}else{1},attempt:if case==Case::Attempt{1}else{0}};
    let mut cut=MissCut::capture(s,Assignment{context:1,owner:who,session});
    assert!(cut.write(Transfer::Interrupted).is_empty());
    if !matches!(case,Case::Early|Case::Hit|Case::NoKeys) {
        let mut output=Vec::new();for n in [1,3,5,43]{output.extend(cut.write(Transfer::Progress(n)));}
        assert_eq!(output,frame(&second));
    }
    let (s,state)=cut.flush(case!=Case::Failed);
    assert!(matches!(s.status(Side::Client,0),Position::FirstWrite(_)));
    if matches!(case,Case::Early|Case::Hit|Case::NoKeys|Case::Failed){assert!(state.is_none());return;}
    assert_eq!(s.status(Side::Server,1),Position::Application(Stage::Closed));
    let mut state=state.unwrap();
    if case==Case::Wire{wire[2]^=1;} else if case==Case::InvalidTag{*wire.last_mut().unwrap()^=1;}
    let framed=frame(&wire);let mut k=0;
    while let ReadStatus::Need(need)=state.read_status() {
        let n=need.min(5);
        assert!(state.read(Transfer::Progress(&framed[k..k+n])));k+=n;
    }
    assert_eq!(k,framed.len());
    let writer=state.answer(Toy{seed:0,check_keys:true},g);
    if !matches!(case,Case::Good|Case::Receipt|Case::ResponseFlush) {assert!(writer.is_none());return;}
    let mut writer=writer.unwrap();let mut result=vec![];
    while matches!(writer.status(),WriteStatus::Pending){
        let n=writer.pending().len().min(3);result.extend_from_slice(writer.advance(Transfer::Progress(n)));
    }
    let response=[b"\x02".as_slice(),b"owner-id",b"\0mine",&[0xac;16]].concat();
    assert_eq!(result,frame(&response));
    let receipt=writer.finish(case!=Case::ResponseFlush);
    if case==Case::ResponseFlush {assert!(receipt.is_none());return;}
    let mut receipt=receipt.unwrap();let mut d=Hash::digest(&response);
    if case==Case::Receipt {d[31]^=1;}
    let r=frame(&d);let mut off=0;
    while let ReadStatus::Need(n)=receipt.status() {
        let n=n.min(7);assert!(receipt.read(Transfer::Progress(&r[off..off+n])));off+=n;
    }
    assert_eq!(receipt.accept::<Hash>(),case==Case::Good);
}
fn main(){
    for c in [Case::Good,Case::Hit,Case::NoKeys,Case::Early,Case::Failed,Case::Owner,Case::Attempt,
              Case::Binding,Case::First,Case::Second,Case::Wire,Case::InvalidTag,Case::ResponseFlush,Case::Receipt]{run(c);}
    println!("14 class, grant, transcript, transport, flush and receipt cases; isolated honest writer");
}
