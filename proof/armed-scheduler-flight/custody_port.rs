//! The public relay can redeem each installed wire result at its addressed query once.
use crate::{FirstWire,Mailbox};
use confined_boundary::{offer,policy::same_bytes};
use issued_inputs::{Cursor,Fields,Submission};
use issued_outputs::{Issued,Packet,RawPort,Reply,Setup,Status};
use query_driver::{Address,Input};
use std::rc::Rc;
use vstd::{prelude::*,rwlock::{RwLock,RwLockPredicate}};

verus! {
enum Cmd {Empty,First(Mailbox),Second([u8;48],[u8;48]),Finish([u8;48]),
    Seal(bool,Rc<Vec<u8>>),Open(Vec<u8>,Option<[u8;32]>)}
struct Allowed;
impl RwLockPredicate<Cmd> for Allowed {open spec fn inv(self,v:Cmd)->bool {true}}
type Shared=Rc<RwLock<Cmd,Allowed>>;
pub struct Switch{link:Shared}
pub struct Port{link:Shared,nonce:[u8;32],offer:Vec<u8>,rows:Ghost<Seq<run_custody::Exchange>>}

fn frame(body:&[u8])->(out:Vec<u8>)
    requires body.len()<=65535,ensures issued_outputs::wraps(out@,body@),
{
    let mut out=vec![0u8;4];offer::write_word(&mut out,0,body.len() as u32);
    let ghost hdr=out@;out.extend_from_slice(body);
    assert(out@.take(4) =~= hdr);assert(out@.skip(4) =~= body@);out
}
fn packet(f:&[u8;48])->(out:Packet)
    ensures issued_outputs::authentic_frame(out),issued_outputs::flight(out)==f@,
{
    let mut point=[0u8;32];point.copy_from_slice(&f[..32]);let mut tag=Vec::new();tag.extend_from_slice(&f[32..]);
    let body=&f[..];assert(body@ =~= f@);assert(point@+tag@ =~= f@);
    Packet{point,tag,frame:frame(body)}
}
pub fn new(nonce:[u8;32],offer:&[u8])->(out:(Switch,Port)) ensures out.1.sent().len()==0,
{
    let link=Rc::new(RwLock::new(Cmd::Empty,Ghost(Allowed)));
    let mut doc=Vec::new();doc.extend_from_slice(offer);
    (Switch{link:Rc::clone(&link)},Port{link,nonce,offer:doc,rows:Ghost(Seq::empty())})
}
impl Switch {
    fn command(&mut self,cmd:Cmd){
        let (_,guard)=self.link.acquire_write();guard.release_write(cmd);
    }
    pub(crate) fn second(&mut self,first:[u8;48],second:[u8;48]){self.command(Cmd::Second(first,second));}
    pub(crate) fn finish(&mut self,second:[u8;48]){self.command(Cmd::Finish(second));}
    pub(crate) fn seal(&mut self,request:bool,ct:Rc<Vec<u8>>){self.command(Cmd::Seal(request,ct));}
    pub(crate) fn open(&mut self,ct:Vec<u8>,digest:Option<[u8;32]>){self.command(Cmd::Open(ct,digest));}
}
impl FirstWire for Switch {
    fn install(&mut self,c:usize,a:usize,f:&[u8;48]) {
        let mut m=Mailbox::empty();m.install(c,a,f);self.command(Cmd::First(m));
    }
}
fn peer(point:&[u8],tag:&[u8],f:&[u8;48])->(ok:bool)
    ensures ok==(point@==f@.take(32) && tag@==f@.skip(32)),
{same_bytes(point,&f[..32]) && same_bytes(tag,&f[32..])}

impl Cmd {
    fn take(&mut self,q:&Submission<'_>)->(out:Option<Reply>)
        requires issued_inputs::faithful(q.event()),
    {
        match (q.port,q.address,q.fields) {
            (Input::InitiatorFirst,Address::Session(1,1),Fields::Unit)=>match self {Cmd::First(m)=>m.reply(q),_=>None},
            (Input::ResponderFlight,Address::Session(1,1),Fields::Peer(p,t))=>{
                let Cmd::Second(first,second)=self else{return None;};if !peer(p,t,first){return None;}
                let out=packet(second);*self=Cmd::Empty;Some(Reply::Second(out,Status::Ok))
            }
            (Input::InitiatorFinish,Address::Session(1,1),Fields::Peer(p,t))=>{
                let Cmd::Finish(second)=self else{return None;};if !peer(p,t,second){return None;}
                *self=Cmd::Empty;Some(Reply::Finish(Status::Ok))
            }
            (ch,Address::Message(1,1,1),Fields::Send(m,false,0))=>{
                let Cmd::Seal(request,ct)=self else{return None;};
                if !(matches!(ch,Input::InitiatorSend) && *request || matches!(ch,Input::ResponderSend) && !*request)
                    || m.len()>65519 || ct.len()!=m.len()+16{return None;}
                let w=frame(ct);let out=if *request{Reply::Request(0,Rc::clone(ct),w)}else{Reply::Response(0,Rc::clone(ct),w)};
                *self=Cmd::Empty;Some(out)
            }
            (ch,Address::Message(1,1,1),Fields::Receive(0,actual))=>{
                let Cmd::Open(ct,digest)=self else{return None;};
                if !same_bytes(ct,actual){return None;}
                match (*digest,ch) {
                    (None,Input::ResponderReceive)=>{*self=Cmd::Empty;None}
                    (Some(d),Input::InitiatorReceive)=>{*self=Cmd::Empty;Some(Reply::Receipt(frame(&d[..])))}
                    _=>None,
                }
            }
            _=>None,
        }
    }
}
impl RawPort for Port {
    closed spec fn sent(&self)->Seq<run_custody::Exchange>{self.rows@}
    fn exchange(&mut self,q:&Submission<'_>)->(out:Option<Reply>) {
        let r=match (q.port,q.address,q.fields) {
            (Input::Start,Address::Root,Fields::Unit)=>Some(Reply::Start(Setup{hash_key:Vec::new(),profile:Vec::new(),anchor:Vec::new()},Cursor::Genesis)),
            (Input::Context,Address::Context(1),Fields::Issue(_,ch)) if same_bytes(ch,&self.nonce) && self.offer.len()<=65535=>
                Some(Reply::Context(Cursor::NextResponder(1),Issued::Ready(frame(&ch[..]),frame(&self.offer)))),
            _=>{let (mut cmd,guard)=self.link.acquire_write();let r=cmd.take(q);guard.release_write(cmd);r}
        };self.rows=Ghost(self.rows@.push((q.event(),r)));r
    }
}
}
