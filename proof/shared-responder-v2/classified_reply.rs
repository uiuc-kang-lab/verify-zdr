//! Apply the actual responder admission's projected-first verdict before permitting a registered key release.
use super::*;
use crate::first_publications::{Classification,History};
use crate::prior_membership::PublicProjection;

verus! {
pub struct Unpublished<'run,P:PublicProjection>{
    flight:SecondReply, decision:Classification<P>, run:core::marker::PhantomData<&'run mut &'run ()>,
}
pub enum Classified<'run,P:PublicProjection>{ Protected(Reply), Unpublished(Unpublished<'run,P>) }
impl<'run,P:PublicProjection> Unpublished<'run,P>{
    pub closed spec fn decision(&self)->Classification<P>{self.decision}
    pub closed spec fn flight(&self)->SecondReply{self.flight}
    pub open spec fn valid(&self)->bool {
        &&& self.flight().valid() && self.decision().valid()
        &&& self.flight().event()==self.decision().issued()
        &&& self.decision().result()==(self.flight().id(),self.flight().first(),false)
    }
    pub fn context(&self)->(ctx:usize) ensures ctx==self.flight().id(),
    {self.flight.arguments().0}
    pub fn registered<K:nk::Primitives>(self,peer:owned::ExternalInitiator<'run,K>)
        ->(out:Option<(Reply,[u8;32],owned::ExternalClient<'run,K>)>)
        requires self.valid(),peer.start().generated(),
        ensures out.is_some()==peer.will_complete(self.flight().id(),self.flight().key(),self.flight().first(),self.flight().second()),
            out matches Some((reply,send,c)) ==> ({
                let f=self.flight();let d=interpret(f.event(),Some(reply));
                &&& c.ready() && c.originated() && c.address()==peer.address() && c.address().0==f.id()
                &&& c.local().receive_key()==send@ && c.link()==(peer.start().binding(),seq![f.first()@,f.second()@])
                &&& d.0==AnswerView::External(f.second()@)
                &&& d.1 matches Some(PrivateView::External(address,first,second,rx,tx))
                    && address==f.id() as int+1 && first==f.first()@ && second==f.second()@ && tx==send && rx@==c.local().send_key()
            }),
    {
        let (ctx,key,first,second)=self.flight.arguments();
        let (receive,send,client)=peer.complete(ctx,key,first,second)?;
        Some((self.flight.finish(Status::Leak(receive,send)),send,client))
    }
}
impl<'run,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler> Mail<'run,S,K,H>{
    pub fn classified<P:PublicProjection>(&mut self,raw:&Submission<'_>,past:&History)->(out:Option<Classified<'run,P>>)
        requires past.valid(), old(self).mode() matches Command::Respond(_,o) ==> o.prepared().valid(),
        ensures out matches Some(v) ==> ({
            let w=final(self).mode()->Responded_1;let f=w.first();let ctx=w.address().0;
            let hit=crate::prior_membership::member::<P>(crate::first_publications::extracted(past.events()),ctx,crate::first_publications::point(f));
            &&& final(self).mode()==Command::Responded(ctx,w)
            &&& raw.event().address==query_driver::Address::Session((ctx as int+1) as u128,1)
            &&& raw.event().value==issued_inputs::Value::Peer(f@.take(32),f@.skip(32))
            &&& w.original()==old(self).mode()->Respond_1.prepared() && owned::source_record::<S,K,H>(w.original(),w.worker(),f,w.flight())
            &&& match v {
                Classified::Protected(r)=>hit && interpret(raw.event(),Some(r))==(AnswerView::Protected(w.flight()),None),
                Classified::Unpublished(x)=>!hit && x.valid() && x.decision().events()==past.events() && x.flight().event()==raw.event()
                    && x.flight().id()==ctx && x.flight().first()==f && x.flight().second()@==w.flight()
                    && x.flight().key()==w.original().start().session().key,
            }
        }),
        out.is_none() ==> (*final(self)==*old(self) || final(self).mode() is Empty),
    {
        let admission=admit_responder(raw)?;
        let decision=past.classify::<P>(&admission);
        let (_,_,hit)=decision.parts();
        let flight=self.peer_reply(raw)?;
        assert(decision.result().1@ =~= flight.first()@) by {
            let a=decision.result().1@;let b=flight.first()@;
            assert(a.take(32)+a.skip(32) =~= a);assert(b.take(32)+b.skip(32) =~= b);
        }
        assert(decision.result().1 =~= flight.first());
        assert(decision.result().0==flight.id());
        let ghost worker=self.mode()->Responded_1;
        assert(self.mode()==Command::Responded(flight.id(),worker));
        assert(worker.address().0==flight.id());
        assert(hit==crate::prior_membership::member::<P>(crate::first_publications::extracted(past.events()),flight.id(),crate::first_publications::point(worker.first())));
        if hit {Some(Classified::Protected(flight.finish(Status::Ok)))}
        else {Some(Classified::Unpublished(Unpublished{flight,decision,run:core::marker::PhantomData}))}
    }
}
}
