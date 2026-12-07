//! Replies of the issued V2 game. Only the checked protocol payload enters
//! the relay. A separate protected output receives setup and external sessions.
use application_frame::{FrameWrite, Phase, Transfer, WriteStatus};
use confined_boundary::{offer, policy::same_bytes};
use issued_inputs::{Cursor, Event, Fields, Port, Submission};
use query_driver::{Address, Input};
use std::rc::Rc;
use vstd::prelude::*;
use wire_origin::{Answer, Flight};
pub mod issued_public;

verus! {
pub struct Setup {pub hash_key:Vec<u8>,pub profile:Vec<u8>,pub anchor:Vec<u8>}
pub enum Status { Ok, Leak([u8;32],[u8;32]) }
pub struct Packet { pub point:[u8;32],pub tag:Vec<u8>,pub frame:Vec<u8> }
pub enum Issued { Refused, Ready(Vec<u8>,Vec<u8>) }
pub enum Reply {
    Start(Setup,Cursor), Context(Cursor,Issued), First(Packet), Second(Packet,Status),
    Finish(Status), Request(u64,Rc<Vec<u8>>,Vec<u8>), Response(u64,Rc<Vec<u8>>,Vec<u8>), Receipt(Vec<u8>),
}

pub enum AnswerView {
    Fault, Quiet, Started, Ready(Seq<u8>), Refused, First(Seq<u8>), Protected(Seq<u8>),
    External(Seq<u8>), Finished, Cipher(Seq<u8>), Receipt(Seq<u8>),
}
pub open spec fn view(a:Answer)->AnswerView {
    match a {
        Answer::Fault=>AnswerView::Fault, Answer::Quiet=>AnswerView::Quiet, Answer::Started=>AnswerView::Started,
        Answer::Ready(b)=>AnswerView::Ready(b@), Answer::Refused=>AnswerView::Refused,
        Answer::First(f)=>AnswerView::First(f@), Answer::Protected(f)=>AnswerView::Protected(f@),
        Answer::External(f)=>AnswerView::External(f@), Answer::Finished=>AnswerView::Finished,
        Answer::Cipher(b)=>AnswerView::Cipher(b@), Answer::Receipt(b)=>AnswerView::Receipt(b@),
    }
}
pub open spec fn complete(w:Seq<u8>)->bool {
    w.len()>=4 && offer::word(w,0)==w.len()-4
}
pub open spec fn wraps(w:Seq<u8>,b:Seq<u8>)->bool {complete(w) && w.skip(4)==b}
pub open spec fn flight(p:Packet)->Seq<u8> {p.point@+p.tag@}
pub open spec fn authentic_frame(p:Packet)->bool {p.tag.len()==16 && wraps(p.frame@,flight(p))}
pub open spec fn ciphertext(n:u64,c:Seq<u8>,w:Seq<u8>,m:Seq<u8>)->bool {
    n==0 && c.len()==m.len()+16 && wraps(w,c)
}
pub open spec fn offered(ch:Seq<u8>,echo:Seq<u8>,w:Seq<u8>)->bool {
    wraps(echo,ch) && complete(w) && offer::valid(w.skip(4))
}

pub struct Material {
    pub context:u128, pub first:Flight, pub second:Flight, pub receive:[u8;32], pub send:[u8;32],
}
pub enum PrivateView { Boot(Setup), External(u128,Seq<u8>,Seq<u8>,[u8;32],[u8;32]) }
pub open spec fn external(m:Material)->PrivateView {
    PrivateView::External(m.context,m.first@,m.second@,m.receive,m.send)
}
pub type Decision=(AnswerView,Option<PrivateView>);
pub open spec fn fault()->Decision {(AnswerView::Fault,None)}

pub open spec fn interpret(e:Event,r:Option<Reply>)->Decision {
    if r.is_none() {(AnswerView::Quiet,None)} else {
    match (e.port,e.address,e.value,r.unwrap()) {
        (Input::Start,Address::Root,issued_inputs::Value::Unit,Reply::Start(setup,Cursor::Genesis))=>
            (AnswerView::Started,Some(PrivateView::Boot(setup))),
        (Input::Context,Address::Context(i),issued_inputs::Value::Issue(_,ch),Reply::Context(Cursor::NextResponder(j),out)) if i==j=>
            match out {
                Issued::Refused=>(AnswerView::Refused,None),
                Issued::Ready(echo,w) if offered(ch,echo@,w@)=>(AnswerView::Ready(w@.skip(4)),None),
                _=>fault(),
            },
        (Input::InitiatorFirst,_,issued_inputs::Value::Unit,Reply::First(p)) if authentic_frame(p)=>(AnswerView::First(flight(p)),None),
        (Input::InitiatorFinish,_,issued_inputs::Value::Peer(..),Reply::Finish(Status::Ok))=>(AnswerView::Finished,None),
        (Input::ResponderFlight,Address::Session(i,1),issued_inputs::Value::Peer(g,t),Reply::Second(p,status)) if authentic_frame(p) && g.len()==32 && t.len()==16=>
            match status {
                Status::Ok=>(AnswerView::Protected(flight(p)),None),
                Status::Leak(rx,tx)=>(AnswerView::External(flight(p)),Some(PrivateView::External(i,g+t,flight(p),rx,tx))),
            },
        (Input::InitiatorSend,_,issued_inputs::Value::Send(msg,_,0),Reply::Request(n,c,w))|
        (Input::ResponderSend,_,issued_inputs::Value::Send(msg,_,0),Reply::Response(n,c,w))=>if ciphertext(n,c@,w@,msg) {(AnswerView::Cipher(c@),None)} else {fault()},
        (Input::InitiatorReceive,_,issued_inputs::Value::Receive(0,_),Reply::Receipt(w)) if complete(w@) && w.len()==36=>(AnswerView::Receipt(w@.skip(4)),None),
        _=>fault(),
    }}
}

fn complete_frame(w:&[u8])->(ok:bool) ensures ok==complete(w@) {
    w.len()>=4 && offer::read_word(w,0) as usize==w.len()-4
}
fn matches_frame(w:&[u8],body:&[u8])->(ok:bool) ensures ok==wraps(w@,body@) {
    complete_frame(w) && same_bytes(&w[4..],body)
}
fn joined(g:&[u8],t:&[u8])->(f:Flight)
    requires g.len()==32,t.len()==16, ensures f@==g@+t@,
{
    let mut f=[0;48];
    f[..32].copy_from_slice(g);
    f[32..].copy_from_slice(t);
    assert(f@ =~= g@+t@); f
}
fn packet(p:&Packet)->(f:Option<Flight>)
    ensures f.is_some()==authentic_frame(*p), f matches Some(v) ==> v@==flight(*p),
{
    if p.tag.len()!=16 {return None;}
    let f=joined(&p.point,&p.tag);
    if matches_frame(&p.frame,&f) {Some(f)} else {None}
}
fn context(ch:&[u8;32],out:Issued)->(a:Answer)
    ensures (view(a),None::<PrivateView>)==match out {
        Issued::Refused=>(AnswerView::Refused,None),
        Issued::Ready(echo,w) if offered(ch@,echo@,w@)=>(AnswerView::Ready(w@.skip(4)),None),
        _=>fault(),
    },
{
    match out {
        Issued::Refused=>Answer::Refused,
        Issued::Ready(echo,mut w)=>{
            if !matches_frame(&echo,ch) || !complete_frame(&w) || offer::decode(&w[4..]).is_none() {return Answer::Fault;}
            Answer::Ready(w.split_off(4))
        },
    }
}
fn sent(msg:&[u8],n:u64,ct:Rc<Vec<u8>>,w:&[u8])->(a:Answer)
    ensures view(a)==if ciphertext(n,ct@,w@,msg@) {AnswerView::Cipher(ct@)} else {AnswerView::Fault},
{
    if n!=0 || ct.len()<16 || ct.len()-16!=msg.len() || !matches_frame(w,ct.as_slice()) {return Answer::Fault;}
    Answer::Cipher(ct)
}

pub struct Pending { writer:FrameWrite, material:Material }
pub struct Flushed { material:Material }
impl Pending {
    pub closed spec fn material(&self)->Material {self.material}
    pub closed spec fn writer(&self)->FrameWrite {self.writer}
    pub open spec fn valid(&self)->bool {
        self.writer().valid() && self.writer().phase()==Phase::SecondFlight &&
        self.writer().wire()==application_frame::frame(self.material().second@)
    }
    fn new(m:Material)->(p:Self)
        ensures p.material()==m,p.valid(),p.writer().cursor()==0,
    {
        let mut body=Vec::new();body.extend_from_slice(&m.second);assert(body@ =~= m.second@);
        let w=match FrameWrite::new(Phase::SecondFlight,body) {Some(w)=>w,None=>unreachable!()};
        Pending{writer:w,material:m}
    }
    pub fn pending(&self)->(b:&[u8]) requires self.valid(),
        ensures b@==if self.writer().state()==WriteStatus::Pending {
            self.writer().wire().subrange(self.writer().cursor() as int,self.writer().limit())}else{Seq::empty()},
    {self.writer.pending()}
    pub fn advance(&mut self,t:Transfer<usize>)->(b:&[u8])
        requires old(self).valid(),
        ensures final(self).valid(), final(self).material()==old(self).material(),
            final(self).writer().prefix()==old(self).writer().prefix()+b@,
            b@==old(self).writer().wire().subrange(old(self).writer().cursor() as int,final(self).writer().cursor() as int),
            t is Interrupted ==> final(self).writer()==old(self).writer(),
    {self.writer.advance(t)}
    pub fn flush(self,ok:bool)->(out:Option<Flushed>)
        requires self.valid(),
        ensures out.is_some()==(ok && self.writer().state()==WriteStatus::Complete),
            out matches Some(f) ==> f.material()==self.material()
                && self.writer().prefix()==application_frame::frame(self.material().second@),
    {
        if ok && matches!(self.writer.status(),WriteStatus::Complete) {
            proof {self.writer.bounds();}
            Some(Flushed{material:self.material})
        } else {None}
    }
}
impl Flushed {
    pub closed spec fn material(&self)->Material {self.material}
    // Move ownership to the protected external continuation after verifying its epoch.
    pub fn bind(self,context:usize)->(m:Option<Material>)
        ensures m==if self.material().context==context+1 {Some(self.material())} else {None},
    {
        if self.material.context==context as u128+1 {Some(self.material)} else {None}
    }
}
pub enum Private { Boot(Setup), External(Pending) }
impl Private {
    pub open spec fn value(&self)->PrivateView {
        match self {Self::Boot(s)=>PrivateView::Boot(*s),Self::External(p)=>external(p.material())}
    }
    pub open spec fn fresh(&self)->bool {
        match self {Self::External(p)=>p.valid() && p.writer().cursor()==0,_=>true}
    }
}

fn decode(input:&Submission<'_>,raw:Option<Reply>)->(result:(Answer,Option<Private>))
    ensures (view(result.0),match result.1 {Some(p)=>Some(p.value()),None=>None})==interpret(input.event(),raw),
            result.1 matches Some(v) ==> v.fresh(),
{
    proof {input.describes();}
    let Some(reply)=raw else {return (Answer::Quiet,None);};
    let a=match (input.port,input.address,&input.fields,reply) {
        (Input::Start,Address::Root,Fields::Unit,Reply::Start(setup,Cursor::Genesis))=>
            return (Answer::Started,Some(Private::Boot(setup))),
        (Input::Context,Address::Context(i),Fields::Issue(_,ch),Reply::Context(Cursor::NextResponder(j),out)) if i==j=>context(ch,out),
        (Input::InitiatorFirst,_,Fields::Unit,Reply::First(p))=>match packet(&p) {Some(f)=>Answer::First(f),None=>Answer::Fault},
        (Input::InitiatorFinish,_,Fields::Peer(..),Reply::Finish(Status::Ok))=>Answer::Finished,
        (Input::ResponderFlight,Address::Session(i,1),Fields::Peer(g,t),Reply::Second(p,status))=>{
            let Some(f)=packet(&p) else {return (Answer::Fault,None);};
            if g.len()!=32 || t.len()!=16 {return (Answer::Fault,None);}
            match status {
                Status::Ok=>Answer::Protected(f),
                Status::Leak(receive,send)=>{
                    let m=Material{context:i,first:joined(g,t),second:f,receive,send};
                    return (Answer::External(f),Some(Private::External(Pending::new(m))));
                },
            }
        },
        (Input::InitiatorSend,_,Fields::Send(msg,_,0),Reply::Request(n,c,w))|
        (Input::ResponderSend,_,Fields::Send(msg,_,0),Reply::Response(n,c,w))=>sent(msg,n,c,&w),
        (Input::InitiatorReceive,_,Fields::Receive(0,_),Reply::Receipt(mut w)) if w.len()==36 && complete_frame(&w)=>Answer::Receipt(w.split_off(4)),
        _=>Answer::Fault,
    };
    (a,None)
}

pub trait RawPort {
    spec fn sent(&self)->Seq<(Event,Option<Reply>)>;
    fn exchange(&mut self,input:&Submission<'_>)->(out:Option<Reply>)
        requires issued_inputs::faithful(input.event()),
        ensures final(self).sent()==old(self).sent().push((input.event(),out));
}
pub trait ProtectedSink {
    spec fn entries(&self)->Seq<PrivateView>;
    fn retain(&mut self,value:Private)
        requires value.fresh(),
        ensures final(self).entries()==old(self).entries().push(value.value());
}
pub struct Replies<G:RawPort,S:ProtectedSink> {
    game:G, sink:S, normalized:Ghost<Seq<(Event,Answer)>>,
}
pub open spec fn effects(xs:Seq<(Event,Option<Reply>)>)->Seq<PrivateView> decreases xs.len() {
    if xs.len()==0 {Seq::empty()} else {
        let (e,raw)=xs.last();let prev=effects(xs.drop_last());
        match interpret(e,raw).1 {Some(v)=>prev.push(v),None=>prev}
    }
}
impl<G:RawPort,S:ProtectedSink> Replies<G,S> {
    pub closed spec fn raw(&self)->Seq<(Event,Option<Reply>)> {self.game.sent()}
    pub closed spec fn private_log(&self)->Seq<PrivateView> {self.sink.entries()}
    pub fn new(game:G,sink:S)->(s:Self)
        requires game.sent().len()==0,sink.entries().len()==0,ensures s.events().len()==0,s.consistent(),
    {
        assert(sink.entries() =~= Seq::<PrivateView>::empty());
        Replies{game,sink,normalized:Ghost(Seq::empty())}
    }
}
impl<G:RawPort,S:ProtectedSink> Port for Replies<G,S> {
    closed spec fn events(&self)->Seq<(Event,Answer)> {self.normalized@}
    open spec fn consistent(&self)->bool {
        &&& self.raw().len()==self.events().len() && self.private_log()==effects(self.raw())
        &&& forall|i:int| 0<=i<self.raw().len() ==> {
            let (e,r)=#[trigger] self.raw()[i]; let (event,out)=self.events()[i];
            e==event && view(out)==interpret(e,r).0
        }
    }
    fn submit(&mut self,input:Submission<'_>)->(out:Answer) {
        let raw=self.game.exchange(&input);
        let (out,aux)=decode(&input,raw);
        if let Some(value)=aux {self.sink.retain(value);}
        proof {
            self.normalized=Ghost(self.normalized@.push((input.event(),out)));
            assert(self.raw().drop_last() =~= old(self).raw());
            assert forall|i:int| 0<=i<self.raw().len() implies ({
                let (e,r)=#[trigger] self.raw()[i]; let (event,out)=self.events()[i];
                e==event && view(out)==interpret(e,r).0
            }) by {
                if i<old(self).raw().len() {assert(self.raw()[i]==old(self).raw()[i]);}
            }
        }
        out
    }
}
}
