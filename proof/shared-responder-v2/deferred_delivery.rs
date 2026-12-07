//! Retain a classified responder and deliver the bytes its addressed write actually transferred.
use super::*;
use confined_boundary::effects::{self,Io};
use crate::peer_transport::PeerTransport;

verus! {
/// The transport reports its cumulative application-byte output.
pub trait Recorded:Io {
    fn emitted(&self)->(bytes:&[u8]) ensures bytes@==self.observed();
}

pub struct ExternalWrite<'run,S:server::Primitives,K:nk::Primitives,H:Handler>{
    ctx:usize,pending:owned::SourceSecond<'run,S,K,H>,
}
pub enum Deferred<'run,S:server::Primitives,K:nk::Primitives,H:Handler>{
    Protected(Reply),External(ExternalWrite<'run,S,K,H>),
}

impl<'run,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler> Mail<'run,S,K,H>{
    /// A prior honest publication stays on the protected path. A miss transfers the original worker once.
    pub fn deferred<P:PublicProjection>(&mut self,raw:&Submission<'_>,past:&History)
        ->(out:Option<Deferred<'run,S,K,H>>)
        requires past.valid(),old(self).mode() matches Command::Respond(_,o) ==> o.prepared().valid(),
        ensures out matches Some(Deferred::Protected(r)) ==> ({
            let w=final(self).mode()->Responded_1;let ctx=w.address().0;
            &&& final(self).mode()==Command::Responded(ctx,w)
            &&& raw.event().address==query_driver::Address::Session((ctx as int+1) as u128,1)
            &&& raw.event().value==issued_inputs::Value::Peer(w.first()@.take(32),w.first()@.skip(32))
            &&& crate::prior_membership::member::<P>(crate::first_publications::extracted(past.events()),ctx,crate::first_publications::point(w.first()))
            &&& interpret(raw.event(),Some(r))==(AnswerView::Protected(w.flight()),None)
        }),
        out matches Some(Deferred::External(e)) ==> ({
            let w=e.source();let ctx=w.address().0;
            &&& e.context()==ctx && w.flight().len()==48 && final(self).mode() is Empty
            &&& raw.event().address==query_driver::Address::Session((ctx as int+1) as u128,1)
            &&& raw.event().value==issued_inputs::Value::Peer(w.first()@.take(32),w.first()@.skip(32))
            &&& !crate::prior_membership::member::<P>(crate::first_publications::extracted(past.events()),ctx,crate::first_publications::point(w.first()))
            &&& w.original()==old(self).mode()->Respond_1.prepared()
            &&& owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight())
        }),
        out.is_none() ==> *final(self)==*old(self) || final(self).mode() is Empty,
    {
        match self.classified::<P>(raw,past)? {
            Classified::Protected(reply)=>Some(Deferred::Protected(reply)),
            Classified::Unpublished(flight)=>{
                let ctx=flight.context();
                let pending=self.take_second(ctx).unwrap();
                Some(Deferred::External(ExternalWrite{ctx,pending}))
            },
        }
    }
}

pub struct Sent {ctx:usize,wire:Vec<u8>}
impl Sent {
    pub closed spec fn context(&self)->usize{self.ctx}
    pub closed spec fn bytes(&self)->Seq<u8>{self.wire@}
    pub fn attach<'run,K:nk::Primitives>(self,peer:owned::ExternalInitiator<'run,K>)
        ->(out:Option<PeerTransport<'run,K>>)
        requires peer.start().generated(),
        ensures out.is_some()==(self.context()==peer.address().0 && self.bytes().len()<=52),
            out matches Some(t) ==> t.valid() && t.source()==self.bytes() && t.peer().origin()==peer
                && t.peer().prefix().len()==0 && t.peer().address()==self.context(),
    {PeerTransport::new(self.ctx,self.wire,peer)}
}

impl<'run,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler> ExternalWrite<'run,S,K,H>{
    pub closed spec fn context(&self)->usize{self.ctx}
    pub closed spec fn source(&self)->owned::SourceSecond<'run,S,K,H>{self.pending}
    /// The issued game publishes the second body before its separate socket write.
    pub fn public_answer(&self)->(out:wire_origin::Answer)
        ensures out matches wire_origin::Answer::External(b) && b@==self.source().flight(),
    {wire_origin::Answer::External(self.pending.wire_bytes())}

    pub fn publish<I:Recorded>(self,io:&mut I,loan:&owned::SourceLoan<'run,'_>,seat:owned::SourceSeat<'run>)
        ->(out:(Sent,Option<owned::SourceAuthorized<'run,S,K,H>>))
        requires ({let w=self.source();
            &&& self.context()==w.address().0 && w.flight().len()==48 && w.original().producer().ready()
            &&& owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight())
        }),
        ensures ({let w=self.source();let bytes=out.0.bytes();let calls=final(io).log().skip(old(io).log().len() as int);
            &&& out.0.context()==self.context() && final(io).observed()==old(io).observed()+bytes
            &&& bytes.len()<=52 && bytes==effects::frame(w.flight()).take(bytes.len() as int)
            &&& owned::flight_return(old(io).log(),final(io).log(),bytes,w.flight(),48,calls==effects::committed(w.flight()))
            &&& out.1.is_some()==(calls==effects::committed(w.flight()) && w.address()==seat.address()
                && owned::roster_authorizes(loan.actual(),w.worker().who()))
            &&& out.1 matches Some(a) ==> a.valid() && a.finished().worker()==w.worker()
                && a.finished().address()==w.address() && a.finished().original()==w.original()
                && a.finished().first()==w.first() && a.finished().second()==w.flight() && bytes==effects::frame(w.flight())
        }),
    {
        let begin=io.emitted().len();
        let ghost body=self.source().flight();
        let done=self.pending.write(io);
        let sent=&io.emitted()[begin..];
        let mut wire=Vec::new();wire.extend_from_slice(sent);
        proof {
            let end=io.observed();let before=old(io).observed();
            let n=choose|n:int| 0<=n<=effects::frame(body).len() && end==before+effects::frame(body).take(n);
            assert(wire@ =~= end.skip(before.len() as int));
            assert(wire@ =~= effects::frame(body).take(n));
            assert(effects::frame(body).len()==52);
            if done.is_some(){assert(wire@ =~= effects::frame(body));}
        }
        let cert=match done{Some(d)=>loan.certify(seat,d),None=>None};
        (Sent{ctx:self.ctx,wire},cert)
    }
}
}
