//! Consume the reached second flight and retain the actual roles and their exact buffers.
use vstd::prelude::*;
use confined_boundary::{effects::{self,Io,Hash},noise_nk::{Channel,Primitives}};
use roster::{Direction,stock,workers,two,product::rows,second_mix};
use crate::{activation as op,client,flights,flights::Second,generator as gen,operands,slots};
#[cfg(verus_keep_ghost)] use confined_boundary::composition::Transport;
verus! {
pub struct Request<P:Primitives>{wire:op::Buffer,caller:op::Initiator<P>,peer:op::Responder<P>,
    original:Ghost<client::Established<Channel<P>>>}
impl<P:Primitives> Request<P>{
    pub closed spec fn buffer(&self)->op::Buffer{self.wire}
    pub closed spec fn left(&self)->client::Established<Channel<P>>{self.original@}
    pub closed spec fn right(&self)->op::Responder<P>{self.peer}
    pub closed spec fn waiting(&self)->op::Initiator<P>{self.caller}
    pub open spec fn valid(&self)->bool{
        let b=self.buffer();let a=self.left().approval();let owner=b.owner();
        &&& b.valid() && b.phase()==3 && self.waiting().owner()==owner && self.right().owner()==owner
        &&& self.waiting().pending().is_some() && self.waiting().pending().unwrap().cap()==a.max_response
        &&& self.left().valid() && self.right().channel().unwrap().session()==self.left().transport().session()
        &&& self.right().channel().unwrap().transcript()==self.left().transport().transcript()
        &&& self.left().transport().transcript().len()==2
        &&& self.right().caps()==(a.max_request,a.max_response) && self.right().channel().is_some()
        &&& stock::supported(Direction::Initiator,a.max_request) && stock::supported(Direction::Responder,a.max_response)
        &&& b.wire()==gen::frame::<P>(self.left().transport().send_key(),Direction::Initiator,a.max_request)
    }
    pub fn read(&mut self,owner:usize,budget:usize)->(out:Option<(&[u8],bool)>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).buffer().wire()==old(self).buffer().wire(),
            final(self).left()==old(self).left(),final(self).right()==old(self).right(),
            final(self).buffer().owner()==old(self).buffer().owner(),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some((b,end)) ==> owner==old(self).buffer().owner()
                && final(self).buffer().ended()==end && final(self).buffer().offset()==old(self).buffer().offset()+b.len(),
    {self.wire.read(owner,3,budget)}
}
// Neither the address nor the limits are supplied by the router at this transition.
pub fn start<P:Primitives>(s:Second<P>)->(out:Option<Request<P>>)
    requires s.approved().valid(),s.kept().session()==s.approved().session(),
        s.kept().transcript()==seq![s.approved().first(),s.packet()],
    ensures out matches Some(t) ==> t.valid() && t.left().valid() && t.left().approval()==s.approved().approval()
        && t.left().transport().session()==s.kept().session() && t.left().transport().transcript()==s.kept().transcript()
        && t.buffer().owner()==s.flight().socket() && t.right().channel()==Some(s.kept())
        && t.buffer().offset()==0 && !t.buffer().ended() && s.flight().bytes().len()==52,
{
    let owner=s.flight.owner;
    let complete=flights::finish(s)?;
    let (q,r)=complete.client.limits();
    if q<8 || q>61440 || r==0 || r>61440{return None;}
    let ghost original=complete.client;
    let (wire,caller)=complete.client.simulation_request(owner)?;
    let peer=op::Responder::enroll(owner,complete.service,q,r);
    Some(Request{wire,caller,peer,original:Ghost(original)})
}
pub struct Response<P:Primitives>{wire:op::Buffer,caller:op::Initiator<P>,request:Ghost<Request<P>>}
impl<P:Primitives> Response<P>{
    pub closed spec fn buffer(&self)->op::Buffer{self.wire}
    pub closed spec fn waiting(&self)->op::Initiator<P>{self.caller}
    pub closed spec fn source(&self)->Request<P>{self.request@}
    pub open spec fn valid(&self)->bool{
        let q=self.source();let b=self.buffer();let a=q.left().approval();let peer=q.right().channel().unwrap();
        &&& q.valid() && q.buffer().ended() && b.valid() && b.phase()==4 && b.owner()==q.buffer().owner()
        &&& b.wire()==gen::frame::<P>(peer.send_key(),Direction::Responder,a.max_response)
        &&& self.waiting().pending() matches Some(p) ==> self.waiting().owner()==b.owner() && p.cap()==a.max_response
    }
    pub fn read(&mut self,owner:usize,budget:usize)->(out:Option<(&[u8],bool)>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).buffer().wire()==old(self).buffer().wire(),
            final(self).source()==old(self).source(),final(self).buffer().owner()==old(self).buffer().owner(),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some((b,end)) ==> owner==old(self).buffer().owner() && final(self).buffer().ended()==end
                && final(self).buffer().offset()==old(self).buffer().offset()+b.len(),
    {self.wire.read(owner,4,budget)}
    pub fn receipt<I:Io,D:Hash>(&mut self,owner:usize,io:&mut I)->(ok:Option<bool>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).source()==old(self).source(),final(self).buffer()==old(self).buffer(),
            ok.is_some()==(owner==old(self).buffer().owner() && old(self).buffer().ended() && old(self).waiting().pending().is_some()),
            ok.is_none() ==> *final(self)==*old(self) && final(io).observed()==old(io).observed(),
            ok.is_some() ==> final(self).waiting().pending().is_none() &&
                effects::extension(old(io).observed(),final(io).observed(),effects::frame(D::digest(old(self).buffer().wire().skip(4))@)),
            ok==Some(true) ==> final(io).observed()==old(io).observed()+effects::frame(D::digest(old(self).buffer().wire().skip(4))@),
    {
        if owner!=self.wire.session_owner(){return None;}
        op::receipt::<P,I,D>(&mut self.caller,&self.wire,io)
    }
}
pub open spec fn reached<P:Primitives>(slot:Option<Request<P>>,owner:usize)->bool {
    slot matches Some(q) && q.buffer().owner()==owner && q.buffer().ended()
}
pub fn respond<P:Primitives>(slot:&mut Option<Request<P>>,owner:usize)->(out:Option<Response<P>>)
    requires *old(slot) matches Some(q) ==> q.valid(),
    ensures !reached(*old(slot),owner) ==> *final(slot)==*old(slot) && out.is_none(),
        reached(*old(slot),owner) ==> final(slot).is_none(),
        out matches Some(s) ==> reached(*old(slot),owner) && s.valid() && Some(s.source())==*old(slot) &&
            s.waiting()==s.source().waiting() && s.buffer().offset()==0 && !s.buffer().ended(),
{
    let at=slot.as_ref()?;
    if owner!=at.wire.session_owner() || !at.wire.session_complete(){return None;}
    let input=slot.take()?;
    let ghost before=input;
    let mut peer=input.peer;
    let wire=op::respond(&mut peer,&input.wire)?;
    Some(Response{wire,caller:input.caller,request:Ghost(before)})
}
pub proof fn projected<P:Primitives,D:Hash>(s:Response<P>,w:workers::Worker,h:workers::Views,j:nat,t:operands::Trace)
    requires s.valid(),({
        let q=s.source();let l=q.left().transport();let r=q.right().channel().unwrap();let a=q.left().approval();
        let target=workers::view::<P>(w,h,j,false);let f=(w.choose)(h);let x=(f.policies)(rows::context(w.law,j));
        let ctx=(x.application)(target.history);
        &&& operands::aligned::<P>(w,h,j,r.transcript()[0],r.transcript()[1],t)
        &&& second_mix::client_keys(l,t.ck2) && second_mix::server_keys(r,t.ck2)
        &&& r.endpoint()==confined_boundary::handshake::Endpoint::Server
        &&& !l.failed() && !r.failed() && !l.send_used() && !r.send_used() && !l.receive_used() && !r.receive_used()
        &&& target.traffic.is_some() && slots::selects(ctx.0,Direction::Initiator,a.max_request)
        &&& slots::selects((ctx.1)(Some(q.buffer().wire())),Direction::Responder,a.max_response)
        &&& slots::agrees::<P>(l.send_key(),Direction::Initiator,a.max_request)
        &&& slots::agrees::<P>(r.send_key(),Direction::Responder,a.max_response)
    }),
    ensures ({
        let v=workers::view::<P>(w,h,j,false);let req=s.source().buffer().wire();let res=s.buffer().wire();
        &&& v.traffic==Some((Some(req),Some(res)))
        &&& effects::frame(D::digest(v.traffic.unwrap().1.unwrap().skip(4))@)==effects::frame(D::digest(res.skip(4))@)
    }),
{
    let q=s.source();let l=q.left().transport();let r=q.right().channel().unwrap();let a=q.left().approval();
    let f=(w.choose)(h);let start=two::start(w.law,f);let ts=r.transcript();
    q.left().endpoint_binding();
    slots::provenance::<P>(start,j,l,r,t.a,t.e,ts[0],t.ck1,t.h1,ts[1],t.ck2,t.h2);
    slots::alternate::<P,D>(w,h,j,a.max_request,a.max_response,l,r,q.buffer().wire(),s.buffer().wire(),
        effects::frame(D::digest(s.buffer().wire().skip(4))@));
}

}
