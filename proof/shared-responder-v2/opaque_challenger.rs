//! Private post-processing of the issued CryptoVerif responder's single output.
//! Responder implements the challenger channel. Only Answer and writer observations go to the relay.
use super::{Answer, Material, Packet, Private, Reply, Status};
#[cfg(verus_keep_ghost)]
use super::{AnswerView, Decision, PrivateView, external, flight, interpret, view};
use crate::public_second_writer::{Action,Cursor,Observation,Phase};
#[cfg(verus_keep_ghost)]
use crate::public_second_writer::{next_offset,next_phase,output};
use confined_boundary::policy::same_bytes;
use query_driver::{Call,Input};
#[cfg(verus_keep_ghost)] use query_driver::Address;
use wire_origin::Payload;
use vstd::prelude::*;

verus! {
pub struct WireReply {
    pub point:[u8;32], pub tag:Vec<u8>, pub status:Vec<u8>, pub frame:Vec<u8>,
}

pub open spec fn encoding(status:Status)->Seq<u8> {
    match status {Status::Ok=>seq![0u8],Status::Leak(rx,tx)=>seq![1u8]+rx@+tx@}
}
pub proof fn unique_encoding(a:Status,b:Status)
    requires encoding(a)==encoding(b),
    ensures a==b,
{
    if let (Status::Leak(x,y),Status::Leak(u,v))=(a,b) {
        assert(x@ =~= encoding(a).subrange(1,33));
        assert(u@ =~= encoding(b).subrange(1,33));
        assert(y@ =~= encoding(a).subrange(33,65));
        assert(v@ =~= encoding(b).subrange(33,65));
        assert(x =~= u); assert(y =~= v);
    } else {
        if a is Leak {assert(encoding(a).len()==65);}
        if b is Leak {assert(encoding(b).len()==65);}
    }
}
pub open spec fn well_encoded(s:Seq<u8>)->bool {
    (s.len()==1 && s[0]==0) || (s.len()==65 && s[0]==1)
}
pub open spec fn classification(s:Seq<u8>)->Status { choose|t:Status| encoding(t)==s }

pub fn encode_status(s:&Status)->(v:Vec<u8>)
    ensures v@==encoding(*s),well_encoded(v@),classification(v@)==s,
{
    let mut v=Vec::new();
    match s {
        Status::Ok=>v.push(0),
        Status::Leak(rx,tx)=>{v.push(1); v.extend_from_slice(rx); v.extend_from_slice(tx);}
    }
    assert(v@ =~= encoding(*s));
    assert(exists|t:Status| encoding(t)==v@);
    proof {unique_encoding(*s,classification(v@));}
    v
}

fn read_status(s:&[u8])->(out:Option<Status>)
    ensures out.is_some()==well_encoded(s@),
        out matches Some(t) ==> encoding(t)==s@ && t==classification(s@),
{
    let t=if s.len()==1 && s[0]==0 {Status::Ok} else {
        if s.len()!=65 || s[0]!=1 {return None;}
        let mut rx=[0u8;32];
        let mut tx=[0u8;32];
        rx.copy_from_slice(&s[1..33]);
        tx.copy_from_slice(&s[33..65]);
        Status::Leak(rx,tx)
    };
    assert(encoding(t) =~= s@);
    assert(exists|a:Status| encoding(a)==s@);
    proof {unique_encoding(t,classification(s@));}
    Some(t)
}

pub open spec fn event(ctx:usize,first:[u8;48])->issued_inputs::Event {
    let call=Call{channel:Input::ResponderFlight,context:ctx,session:0};
    let payload=Payload::Peer(first);
    issued_inputs::Event{port:Input::ResponderFlight,address:Address::Session((ctx+1) as u128,1),
        value:issued_inputs::tuple(payload),origin:(call,payload)}
}
pub open spec fn decision(ctx:usize,first:[u8;48],raw:Option<WireReply>)->Decision {
    match raw {
        None=>(AnswerView::Quiet,None),
        Some(w) if well_encoded(w.status@)=>interpret(event(ctx,first),
            Some(Reply::Second(Packet{point:w.point,tag:w.tag,frame:w.frame},classification(w.status@)))),
        _=>super::fault(),
    }
}

pub proof fn encoded_status(s:Status)
    ensures well_encoded(encoding(s)),classification(encoding(s))==s,
{
    match s {Status::Ok=>{},Status::Leak(_,_)=>{}}
    assert(exists|t:Status| encoding(t)==encoding(s));
    unique_encoding(s,classification(encoding(s)));
}

pub proof fn external_projection(ctx:usize,first:[u8;48],p:Packet,rx:[u8;32],tx:[u8;32],w:WireReply)
    requires w.point==p.point,w.tag==p.tag,w.frame==p.frame,w.status@==encoding(Status::Leak(rx,tx)),
    ensures decision(ctx,first,Some(w))==if super::authentic_frame(p) {
        (AnswerView::External(flight(p)),Some(PrivateView::External((ctx+1) as u128,first@,flight(p),rx,tx)))
    } else {super::fault()},
{
    encoded_status(Status::Leak(rx,tx));
    assert(first@.take(32)+first@.skip(32) =~= first@);
}

// The game implementation, rather than the relay, owns this interface.
pub trait Responder {
    open spec fn consistent(&self)->bool {true}
    spec fn calls(&self)->Seq<(usize,[u8;48],Option<WireReply>)>;
    fn responder(&mut self,ctx:usize,first:&[u8;48])->(w:Option<WireReply>)
        requires old(self).consistent(),
        ensures final(self).consistent(),final(self).calls()==old(self).calls().push((ctx,*first,w));
}

// Executable connection to the issued game's typed responder port. Other tuple
// variants fail closed; a silent game result remains silent.
fn wire_result(ctx:usize,first:&[u8;48],raw:Option<Reply>)->(wire:Option<WireReply>)
    ensures decision(ctx,*first,wire)==interpret(event(ctx,*first),raw),
        wire.is_none()==raw.is_none(),
        raw matches Some(Reply::Second(p,s)) ==> {
            let w=wire.unwrap();
            &&& w.point==p.point && w.tag==p.tag && w.frame==p.frame && w.status@==encoding(s)
        },
{
    match raw {
        None=>None,
        Some(Reply::Second(packet,status))=>{
            let bytes=encode_status(&status);
            Some(WireReply{point:packet.point,tag:packet.tag,frame:packet.frame,status:bytes})
        },
        Some(_)=>Some(WireReply{point:[0;32],tag:Vec::new(),frame:Vec::new(),status:Vec::new()}),
    }
}

pub struct Slot {
    cursor:Cursor,
    retained:Option<Material>,
    first:[u8;48],
    original:Ghost<Material>,
}
pub struct Handoff {ctx:usize, material:Material}
impl Handoff {
    pub closed spec fn material(&self)->Material {self.material}
    pub closed spec fn address(&self)->usize {self.ctx}
}

impl Slot {
    pub closed spec fn cursor(&self)->Cursor {self.cursor}
    pub closed spec fn material(&self)->Material {self.original@}
    pub closed spec fn valid(&self)->bool {
        &&& self.cursor.valid() && self.material().context==self.cursor.address()+1
        &&& self.first==self.material().first && self.cursor.body()==self.material().second@
        &&& (self.retained==Some(self.material()) && !matches!(self.cursor.phase(),Phase::Taken|Phase::Failed)
           || self.retained.is_none() && matches!(self.cursor.phase(),Phase::Taken|Phase::Failed))
    }
    pub fn progress(&mut self,ctx:usize,action:Action)->(out:Option<Observation>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).material()==old(self).material(),
            out.is_some()==(ctx==old(self).cursor().address() && !(action is Claim)),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some(obs) ==> {
                let c=old(self).cursor();let d=final(self).cursor();
                &&& obs.view()==output(c,action) && d.address()==c.address() && d.wire()==c.wire()
                &&& d.phase()==next_phase(c,action) && d.offset()==next_offset(c,action)
            },
    {
        if ctx!=self.cursor.context() || matches!(action,Action::Claim) {return None;}
        let obs=self.cursor.step(action);
        if matches!(self.cursor.status(),Phase::Failed) {self.retained=None;}
        Some(obs)
    }
    pub fn handoff(&mut self,ctx:usize,first:&[u8;48])->(out:Option<Handoff>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).material()==old(self).material(),
            out.is_some()==(ctx==old(self).cursor().address() && *first==old(self).material().first
                && old(self).cursor().phase()==Phase::Flushed),
            final(self).cursor().address()==old(self).cursor().address(),
            final(self).cursor().wire()==old(self).cursor().wire(),final(self).cursor().offset()==old(self).cursor().offset(),
            out matches Some(h) ==> h.material()==old(self).material() && h.address()==ctx
                && final(self).cursor().phase()==Phase::Taken,
            out.is_none() ==> *final(self)==*old(self),
    {
        proof { if first@==self.first@ {assert(*first =~= self.first);} }
        if ctx!=self.cursor.context() || !same_bytes(first,&self.first)
           || !matches!(self.cursor.status(),Phase::Flushed) {return None;}
        self.cursor.step(Action::Claim);
        let material=self.retained.take().unwrap();
        Some(Handoff{ctx,material})
    }
}

pub open spec fn same_public(a:Slot,b:Slot)->bool {
    &&& a.cursor().address()==b.cursor().address() && a.cursor().wire()==b.cursor().wire()
    &&& a.cursor().offset()==b.cursor().offset() && a.cursor().phase()==b.cursor().phase()
    &&& a.material().first==b.material().first
}

pub fn compare_progress(a:&mut Slot,b:&mut Slot,ctx:usize,action:Action)->(out:(Option<Observation>,Option<Observation>))
    requires old(a).valid(),old(b).valid(),same_public(*old(a),*old(b)),
    ensures final(a).valid(),final(b).valid(),same_public(*final(a),*final(b)),
        final(a).material()==old(a).material(),final(b).material()==old(b).material(),
        out.0.is_some()==out.1.is_some(),
        out.0 matches Some(x) ==> x.view()==out.1.unwrap().view(),
{
    (a.progress(ctx,action),b.progress(ctx,action))
}

pub fn compare_handoff(a:&mut Slot,b:&mut Slot,ctx:usize,first:&[u8;48])->(out:(Option<Handoff>,Option<Handoff>))
    requires old(a).valid(),old(b).valid(),same_public(*old(a),*old(b)),
    ensures final(a).valid(),final(b).valid(),same_public(*final(a),*final(b)),
        out.0.is_some()==out.1.is_some(),
        out.0 matches Some(x) ==> x.material()==old(a).material() && out.1.unwrap().material()==old(b).material()
            && old(a).cursor().phase()==Phase::Flushed && x.address()==ctx && out.1.unwrap().address()==ctx,
{
    (a.handoff(ctx,first),b.handoff(ctx,first))
}

pub open spec fn custody(out:(Answer,Option<Slot>))->Decision {
    (view(out.0),match out.1 {Some(s)=>Some(external(s.material())),None=>None})
}
pub open spec fn fresh(ctx:usize,first:[u8;48],out:(Answer,Option<Slot>))->bool {
    out.1 matches Some(s) ==> s.valid() && s.cursor().address()==ctx &&
        s.cursor().phase()==Phase::Header && s.cursor().offset()==0
        && s.material().first==first && s.cursor().body()==s.material().second@
}

// Keep the original issued frame at every legal public second flight. The
// cursor slices precisely these bytes, even when a later write or flush fails.
pub proof fn published_frame(ctx:usize,first:[u8;48],raw:Option<Reply>,out:(Answer,Option<Slot>))
    requires custody(out)==interpret(event(ctx,first),raw),fresh(ctx,first,out),
    ensures out.0 matches Answer::External(f) ==>
                super::issued_public::returned_frame(raw)==Some(application_frame::frame(f@)),
            out.0 matches Answer::Protected(f) ==>
                super::issued_public::returned_frame(raw)==Some(application_frame::frame(f@)),
            out.1 matches Some(s) ==> super::issued_public::returned_frame(raw)==Some(s.cursor().wire()),
{
    super::issued_public::wire(event(ctx,first),raw);
}

pub fn respond<G:Responder>(game:&mut G,ctx:usize,first:&[u8;48])->(out:(Answer,Option<Slot>))
    requires old(game).consistent(),
    ensures final(game).consistent(),final(game).calls().len()==old(game).calls().len()+1,
        final(game).calls().drop_last()==old(game).calls(),
        final(game).calls().last().0==ctx,final(game).calls().last().1==*first,
        custody(out)==decision(ctx,*first,final(game).calls().last().2),fresh(ctx,*first,out),
{
    let payload=Payload::Peer(*first);
    let call=Call{channel:Input::ResponderFlight,context:ctx,session:0};
    let input=issued_inputs::encode(call,&payload);
    assert(input.event()==event(ctx,*first));
    let wire=game.responder(ctx,first);
    assert(game.calls().drop_last() =~= old(game).calls());
    retain(ctx,first,&input,wire)
}

// The original issued-port client may already have a live setup and session
// history. This borrow returns the same game with precisely one new event.
pub fn respond_issued<G:super::RawPort>(game:&mut G,ctx:usize,first:&[u8;48])->(out:(Answer,Option<Slot>))
    ensures final(game).sent().len()==old(game).sent().len()+1,
        final(game).sent().drop_last()==old(game).sent(),
        final(game).sent().last().0==event(ctx,*first),
        custody(out)==interpret(event(ctx,*first),final(game).sent().last().1),fresh(ctx,*first,out),
{
    let payload=Payload::Peer(*first);
    let call=Call{channel:Input::ResponderFlight,context:ctx,session:0};
    let input=issued_inputs::encode(call,&payload);
    assert(input.event()==event(ctx,*first));
    let raw=game.exchange(&input);
    assert(game.sent().drop_last() =~= old(game).sent());
    let wire=wire_result(ctx,first,raw);
    retain(ctx,first,&input,wire)
}

fn retain(ctx:usize,first:&[u8;48],input:&issued_inputs::Submission<'_>,wire:Option<WireReply>)->(out:(Answer,Option<Slot>))
    requires input.event()==event(ctx,*first),
    ensures custody(out)==decision(ctx,*first,wire),fresh(ctx,*first,out),
{
    let Some(w)=wire else {return (Answer::Quiet,None);};
    let Some(status)=read_status(&w.status) else {return (Answer::Fault,None);};
    let packet=Packet{point:w.point,tag:w.tag,frame:w.frame};
    let (answer,private)=super::decode(input,Some(Reply::Second(packet,status)));
    if let Some(Private::External(pending))=private {
        let material=pending.material;
        let cursor=Cursor::new(ctx,material.second);
        assert(material.first@ =~= first@);
        assert(material.first =~= *first);
        assert(material.context==ctx+1);
        let original=Ghost(material);
        let s=Slot{cursor,first:*first,retained:Some(material),original};
        assert(s.valid());
        (answer,Some(s))
    } else {(answer,None)}
}
}
