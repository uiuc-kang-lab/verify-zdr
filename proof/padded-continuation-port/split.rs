//! Route public handshake actions and continuation ciphertext reads to distinct owners.
use super::{Request,Response};
use crate::{activation::Buffer,flights::Second,forward::{self,PublicPort},wire_port as w};
use confined_boundary::{composition::Transport,effects::{self,Io},noise_nk::Primitives};
use roster::routing as r;
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy)]
pub enum Prefix {
    Issue(usize,[u8;32]),
    First{socket:usize,offset:usize,budget:usize},
    Second{socket:usize,offset:usize,budget:usize},
}
pub open spec fn prefix(cmd:w::Command)->Option<Prefix> {
    match cmd {
        w::Command::Issue(s,n)=>Some(Prefix::Issue(s,n)),
        w::Command::Fragment(k) if k.phase==1=>Some(Prefix::First{socket:k.socket,offset:k.offset,budget:k.budget}),
        w::Command::Fragment(k) if k.phase==2=>Some(Prefix::Second{socket:k.socket,offset:k.offset,budget:k.budget}),
        _=>None,
    }
}
enum Active<P:Primitives>{Request(Request<P>),Response(Response<P>)}
pub struct Lane<P:Primitives>{active:Option<Active<P>>,emitted:Ghost<Seq<u8>>}
impl<P:Primitives> Lane<P>{
    pub closed spec fn buffer(&self)->Option<Buffer>{
        match self.active {Some(Active::Request(q))=>Some(q.buffer()),Some(Active::Response(s))=>Some(s.buffer()),None=>None}
    }
    pub closed spec fn epoch(&self)->Option<Request<P>>{
        match self.active {Some(Active::Request(q))=>Some(q),Some(Active::Response(s))=>Some(s.source()),None=>None}
    }
    pub closed spec fn sent(&self)->Seq<u8>{self.emitted@}
    pub closed spec fn valid(&self)->bool{
        match self.active {
            Some(Active::Request(q))=>q.valid() && self.sent()==q.buffer().wire(),
            Some(Active::Response(s))=>s.valid() && self.sent()==s.buffer().wire(),
            None=>true,
        }
    }
    pub fn empty()->(v:Self) ensures v.valid(),v.buffer().is_none(){let ghost empty=Seq::<u8>::empty();Self{active:None,emitted:Ghost(empty)}}
}
// Only trusted session transitions can create a live lane. The input is the same
// reached second flight; no caller provides a frame, a new address, or a channel.
pub fn handoff<P:Primitives,I:Io>(s:Second<P>,client_wire:&mut I)->(out:Lane<P>)
    requires s.approved().valid(),s.kept().session()==s.approved().session(),
        s.kept().transcript()==seq![s.approved().first(),s.packet()],
    ensures out.valid(),out.buffer() matches Some(b) ==> {
        let q=out.epoch().unwrap();
        &&& b.owner()==s.flight().socket() && b.phase()==3 && b.offset()==0 && !b.ended()
        &&& q.right().channel()==Some(s.kept()) && q.left().transport().session()==s.kept().session()
        &&& final(client_wire).observed()==old(client_wire).observed()+b.wire()
    },
{
    let ghost before=client_wire.observed();
    let Some(q)=super::start(s) else {return Lane::empty();};
    if !q.wire.publish(client_wire){return Lane::empty();}
    let ghost bytes=client_wire.observed().skip(before.len() as int);
    proof {assert(bytes =~= q.buffer().wire());}
    Lane{active:Some(Active::Request(q)),emitted:Ghost(bytes)}
}
pub open spec fn due<P:Primitives>(lane:Lane<P>,socket:usize)->bool {
    lane.buffer() matches Some(b) && b.phase()==3 && b.owner()==socket && b.ended()
}
// A scheduled trusted service action, separate from the public fragment read.
pub fn service<P:Primitives,I:Io>(lane:&mut Lane<P>,socket:usize,service_wire:&mut I)->(published:bool)
    requires old(lane).valid(),
    ensures final(lane).valid(),!due(*old(lane),socket) ==> *final(lane)==*old(lane)
            && *final(service_wire)==*old(service_wire) && !published,
        due(*old(lane),socket) ==> final(lane).buffer().is_some()==published,
        published ==> ({
            let b=final(lane).buffer().unwrap();let q=old(lane).epoch().unwrap();
            &&& b.owner()==socket && b.phase()==4 && b.offset()==0 && !b.ended()
            &&& final(lane).epoch()==Some(q)
            &&& final(service_wire).observed()==old(service_wire).observed()+b.wire()
        }),
{
    let Some(Active::Request(ref q))=lane.active else{return false;};
    if q.wire.session_owner()!=socket || !q.wire.session_complete(){return false;}
    let Some(Active::Request(q))=lane.active.take() else{return false;};
    let mut slot=Some(q);
    let Some(s)=super::respond(&mut slot,socket) else{return false;};
    let ghost before=service_wire.observed();
    if !s.wire.publish(service_wire){return false;}
    let ghost bytes=service_wire.observed().skip(before.len() as int);
    proof {assert(bytes =~= s.buffer().wire());}
    lane.emitted=Ghost(bytes);lane.active=Some(Active::Response(s));true
}
pub open spec fn hit<P:Primitives>(lane:Lane<P>,k:w::Read)->bool {
    lane.buffer() matches Some(b) && b.owner()==k.socket && b.phase()==k.phase && b.offset()==k.offset
        && !b.ended() && k.budget>0 && (k.phase==3 || k.phase==4)
}
pub open spec fn after<P:Primitives>(before:Lane<P>,next:Lane<P>,k:w::Read,out:w::Reply)->bool {
    let b=before.buffer();let c=next.buffer();
    &&& next.valid() && before.sent()==next.sent()
    &&& hit(before,k) ==> {
        let data=w::slice(before.sent(),k);
        &&& w::result(k,Some(out))==Some(data) && c.is_some()
        &&& c.unwrap().wire()==b.unwrap().wire() && c.unwrap().owner()==b.unwrap().owner() && c.unwrap().phase()==b.unwrap().phase()
        &&& c.unwrap().offset()==k.offset+data->Bytes_0.len() && c.unwrap().ended()==data->Bytes_1
        &&& next.epoch().unwrap().left()==before.epoch().unwrap().left()
        &&& next.epoch().unwrap().right()==before.epoch().unwrap().right()
    }
    &&& !hit(before,k) ==> next==before && w::result(k,Some(out)).is_none()
}
fn application<P:Primitives>(lane:&mut Lane<P>,k:w::Read)->(out:w::Reply)
    requires old(lane).valid(),
    ensures after(*old(lane),*final(lane),k,out),
{
    match &mut lane.active {
        Some(Active::Request(q))=>w::app(&mut q.wire,k),
        Some(Active::Response(s))=>w::app(&mut s.wire,k),
        None=>w::Reply::Fragment(k,w::Part::Pending),
    }
}
pub open spec fn routed<P:Primitives>(lanes:Seq<Lane<P>>,next:Seq<Lane<P>>,cmd:w::Command,out:w::Reply)->bool {
    match cmd {
        w::Command::Fragment(k) if k.phase==3 || k.phase==4=>{
            if k.socket<lanes.len() {
                &&& after(lanes[k.socket as int],next[k.socket as int],k,out)
                &&& next==lanes.update(k.socket as int,next[k.socket as int])
            } else {next==lanes && w::result(k,Some(out)).is_none()}
        },
        _=>next==lanes,
    }
}
// The prefix provider type has no phase-3/4 command. It is never invoked
// by a continuation read, including a zero-byte probe after an exact fill.
pub fn dispatch<H:PublicPort<Command=Prefix,Reply=w::Reply>,P:Primitives>(
    h:&mut H,lanes:&mut [Lane<P>],cmd:w::Command)->(out:w::Reply)
    requires forall|i:int|0<=i<old(lanes).len() ==> #[trigger] old(lanes)@[i].valid(),
    ensures routed(old(lanes)@,final(lanes)@,cmd,out),
        match prefix(cmd) {
            Some(c)=>final(h).calls()==old(h).calls()+1 && (final(h).state(),out)==H::transition(old(h).state(),c),
            None=>*final(h)==*old(h) && final(h).calls()==old(h).calls(),
        },
{
    let k=match cmd {
        w::Command::Issue(s,n)=>return forward::activate(h,Prefix::Issue(s,n)),
        w::Command::Fragment(k)=>k,
    };
    match k.phase {
        1=>forward::activate(h,Prefix::First{socket:k.socket,offset:k.offset,budget:k.budget}),
        2=>forward::activate(h,Prefix::Second{socket:k.socket,offset:k.offset,budget:k.budget}),
        3|4=>if k.socket<lanes.len() {
            let out=application(&mut lanes[k.socket],k);
            proof {assert(lanes@ =~= old(lanes)@.update(k.socket as int,lanes@[k.socket as int]));}
            out
        } else {w::Reply::Fragment(k,w::Part::Pending)},
        _=>w::Reply::Unavailable,
    }
}
// Frame equations refer to the original established endpoints only in proof state.
pub proof fn provenance<P:Primitives>(lane:Lane<P>)
    requires lane.valid(),lane.buffer().is_some(),
    ensures ({
        let b=lane.buffer().unwrap();let q=lane.epoch().unwrap();let client=q.left();let server=q.right().channel().unwrap();
        &&& lane.epoch().is_some() && q.valid() && lane.sent()==b.wire() && b.owner()==q.buffer().owner()
        &&& server.session()==client.transport().session() && server.transcript()==client.transport().transcript()
        &&& b.phase()==3 || b.phase()==4
        &&& b.phase()==3 ==> lane.sent()==crate::generator::frame::<P>(client.transport().send_key(),
            roster::Direction::Initiator,client.approval().max_request)
        &&& b.phase()==4 ==> lane.sent()==crate::generator::frame::<P>(server.send_key(),
            roster::Direction::Responder,client.approval().max_response)
    }),
{
    match lane.active {Some(Active::Request(_))=>{},Some(Active::Response(_))=>{},None=>{}}
}
pub proof fn source_step<P:Primitives>(before:Lane<P>,next:Lane<P>,k:w::Read,out:w::Reply,
    views:roster::workers::Views,cursors:Seq<r::Cursor>)
    requires after(before,next,k,out),hit(before,k),k.socket<views.len(),k.socket<cursors.len(),
        cursors[k.socket as int].phase==k.phase,cursors[k.socket as int].offset==k.offset,
        r::slot(views[k.socket as int],k.phase as nat)==r::Slot::Present(before.sent()),
    ensures w::result(k,Some(out))==Some(r::answer(views,cursors,r::Read{address:k.socket as nat,budget:k.budget as nat})),
{}
}
