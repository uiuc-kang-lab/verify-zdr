// This module is the facade over the frozen shared scheduler. Only the lexical
// constructor below can introduce a brand or construct a Factory.
#![forbid(unsafe_code)]
use super::*;
use std::marker::PhantomData;

verus! {
type Invariant<'brand> = PhantomData<&'brand mut &'brand ()>;

pub struct Factory<'brand> { brand:Invariant<'brand> }
pub struct Registrar<'brand> { brand:Invariant<'brand> }

// These fields are never exposed by the executable public interface.
#[derive(Copy,Clone)]
pub struct Grant { slot:usize, attempt:usize, context:usize, id:[u8;8] }
impl Grant {
    pub closed spec fn seat(&self)->usize {self.slot}
    pub closed spec fn address(&self)->(usize,usize) {(self.attempt,self.context)}
    pub closed spec fn request_id(&self)->Seq<u8> {self.id@}
}
pub struct ClientPort<'brand> { grant:Grant, brand:Invariant<'brand> }
pub struct ServicePort<'brand> { grant:Grant, brand:Invariant<'brand> }
pub struct Admission<'brand> { pub client:ClientPort<'brand>, pub service:ServicePort<'brand>, pub wire:usize }

pub struct Hub<'brand,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler> {
    store:SharedConversations<G,P,H,X,A>, brand:Invariant<'brand>,
}
impl<'brand> Factory<'brand> {
    pub fn bind<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        self, scheduler:Scheduler<G,P,H>)->(result:(Hub<'brand,G,P,H,X,A>,Registrar<'brand>))
        where G::Reply:SecondReply,
        requires scheduler.valid(),
        ensures result.0.view().valid(),result.0.view().machine()==scheduler,result.0.view().entries().len()==0,
    {
        (Hub{store:SharedConversations::new(scheduler),brand:PhantomData},Registrar{brand:PhantomData})
    }
}
impl<'brand,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler> Hub<'brand,G,P,H,X,A>
    where G::Reply:SecondReply,
{
    pub closed spec fn view(&self)->SharedConversations<G,P,H,X,A>{self.store}
    pub open spec fn matches(&self,grant:Grant)->bool {
        let k=grant.seat();
        &&& self.view().active(k)
        &&& self.view().entries()[k as int].addr()==grant.address()
        &&& self.view().at(k).id()==grant.request_id()
    }
    fn accepts(&self,grant:&Grant)->(ok:bool)
        requires self.view().valid(),
        ensures ok==self.matches(*grant),
    {
        if grant.slot>=self.store.rows.len(){return false;}
        let entry=&self.store.rows[grant.slot];
        let Some(p)=&entry.private else{return false;};
        entry.attempt==grant.attempt && entry.context==grant.context &&
            confined_boundary::policy::same_bytes(&p.id,&grant.id)
    }

    // Public packet work uses the existing sealed wire borrow; it can neither
    // submit requests nor obtain records. No private port is needed for wire work.
    pub fn public(&mut self,wire:usize)->(w:WireAccess<'_,G,P,H,X,A>)
        ensures w.view()==old(self).view(),w.index()==wire,final(self).view()==w.returned(),
    {self.store.public(wire)}
}
impl<'brand> Registrar<'brand> {
    pub fn admit<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        &self,hub:&mut Hub<'brand,G,P,H,X,A>,pool:&mut ResidentPool<X>,attempt:usize,context:usize,
        handler:A,id:[u8;8],mr:usize,ms:usize)->(r:Option<Admission<'brand>>)
        where G::Reply:SecondReply,
        requires old(hub).view().valid(),old(pool).valid(),handler.ready(),
        ensures final(hub).view().valid(),final(pool).valid(),final(hub).view().machine()==old(hub).view().machine(),
            match r {
                None=>final(hub).view()==old(hub).view() && final(pool).rows()==old(pool).rows(),
                Some(issued)=>{
                    let grant=issued.client.binding();let k=grant.seat();let e=final(hub).view().entries()[k as int];
                    &&& grant==issued.service.binding() && grant.address()==(attempt,context) && grant.request_id()==id@
                    &&& issued.wire==k && k==old(hub).view().entries().len() && final(hub).matches(grant)
                    &&& final(hub).view().entries()==old(hub).view().entries().push(e)
                    &&& old(hub).view().machine().joins(attempt,context,final(hub).view().at(k).receiver().transcript())
                    &&& old(hub).view().machine().protected_context(attempt)==context
                    &&& final(hub).view().at(k).endpoint().producer()==handler
                    &&& attempt<old(pool).rows().len()
                    &&& old(pool).rows()[attempt as int] matches Resident::Application(pair)
                        && pair.client()==final(hub).view().at(k).receiver() && pair.server()==final(hub).view().at(k).endpoint().crypto()
                    &&& final(pool).rows()==old(pool).rows().update(attempt as int,Resident::Closed)
                }
            },
    {
        let slot=hub.store.admit(pool,attempt,context,handler,id,mr,ms)?;
        let grant=Grant{slot,attempt,context,id};
        Some(Admission{client:ClientPort{grant,brand:PhantomData},service:ServicePort{grant,brand:PhantomData},wire:slot})
    }
}
pub open spec fn framed<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    prior:SharedConversations<G,P,H,X,A>,next:SharedConversations<G,P,H,X,A>,grant:Grant)->bool
    where G::Reply:SecondReply,
{
    let k=grant.seat() as int;
    &&& 0<=k<prior.entries().len() && next.entries().len()==prior.entries().len()
    &&& next.entries()==prior.entries().update(k,next.entries()[k])
    &&& next.entries()[k].addr()==grant.address()
}
impl<'brand> ClientPort<'brand> {
    pub closed spec fn binding(&self)->Grant {self.grant}
    pub fn submit<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        &self,hub:&mut Hub<'brand,G,P,H,X,A>,body:&[u8])->(out:Outcome)
        where G::Reply:SecondReply,
        requires old(hub).view().valid(),
        ensures final(hub).view().valid(),if !old(hub).matches(self.binding()) {
            final(hub).view()==old(hub).view() && out==Outcome::Unavailable
        } else {
            let k=self.binding().seat();let before=old(hub).view();let after=final(hub).view();
            &&& framed(before,after,self.binding()) && final(hub).matches(self.binding())
            &&& routed_private(before.at(k),after.at(k),SharedOp::Request(body),SharedOutcome::Request(out))
            &&& after.machine().applications()!=before.machine().applications() ==> {
                let row=after.machine().applications().last();
                &&& row.0.session==self.binding().address().0 && row.0.channel==Input::InitiatorSend
                &&& row.1 matches In::Request(bytes,false) && bytes@==seq![1u8]+self.binding().request_id()+body@
            }
        },
    {
        if !hub.accepts(&self.grant){return Outcome::Unavailable;}
        assert(SharedConversations::fits(old(hub).view().entries()[self.grant.slot as int],old(hub).view().machine()));
        match hub.store.apply(self.grant.slot,SharedOp::Request(body)){
            SharedOutcome::Request(o)=>o,_=>Outcome::Unavailable,
        }
    }

    pub fn deliver<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        &self,hub:&mut Hub<'brand,G,P,H,X,A>)->(out:Option<PrivateResponse>)
        where G::Reply:SecondReply,
        requires old(hub).view().valid(),
        ensures final(hub).view().valid(),final(hub).view().machine()==old(hub).view().machine(),
            if old(hub).matches(self.binding()) && old(hub).view().at(self.binding().seat()).released() {
                let k=self.binding().seat();let prior=old(hub).view().at(k);
                &&& framed(old(hub).view(),final(hub).view(),self.binding()) && !final(hub).view().active(k)
                &&& out==prior.pending() && (out matches Some(p) && records::response_valid(p.record@,self.binding().request_id(),prior.limit()))
            } else {out.is_none() && final(hub).view()==old(hub).view()},
    {
        if !hub.accepts(&self.grant){return None;}
        assert(SharedConversations::fits(old(hub).view().entries()[self.grant.slot as int],old(hub).view().machine()));
        hub.store.deliver(self.grant.slot)
    }
}
impl<'brand> ServicePort<'brand> {
    pub closed spec fn binding(&self)->Grant {self.grant}
    pub fn serve<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        &self,hub:&mut Hub<'brand,G,P,H,X,A>,mode:ReleaseMode)
        where G::Reply:SecondReply,
        requires old(hub).view().valid(),
        ensures final(hub).view().valid(),if !old(hub).matches(self.binding()) {final(hub).view()==old(hub).view()}
            else {
                let k=self.binding().seat();let before=old(hub).view();let after=final(hub).view();
                &&& framed(before,after,self.binding()) && final(hub).matches(self.binding())
                &&& routed_private(before.at(k),after.at(k),SharedOp::Serve(mode),SharedOutcome::Progress)
            },
    {
        if hub.accepts(&self.grant){hub.store.apply(self.grant.slot,SharedOp::Serve(mode));}
    }
}
}

// Higher-ranked callback introduces a fresh, invariant scope. Application
// behavior and every capability construction after this point are verified.
#[cfg(not(verus_keep_ghost))]
pub fn with_private_ports<R>(run: impl for<'brand> FnOnce(Factory<'brand>) -> R) -> R {
    run(Factory { brand: PhantomData })
}
