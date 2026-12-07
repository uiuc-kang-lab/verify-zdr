//! Compose the measured request read, protected handler, client receipt write and service receipt read.
use confined_boundary::{
    composition::Handler,
    effects::{self,Hash,Io,measured_prelude::owned},
    noise_nk as nk,server,
};
use vstd::prelude::*;

verus! {
pub struct Result<K:nk::Primitives,H:Handler,D:nk::Primitives>{
    pub delivered:Option<(owned::Label,Vec<u8>)>,
    pub receipt:Option<bool>,
    after:Ghost<owned::Ready<K,H>>,answer:Ghost<Option<owned::Reply<D>>>,
}
impl<K:nk::Primitives,H:Handler,D:nk::Primitives> Result<K,H,D>{
    pub closed spec fn receipt_result(&self)->Option<bool>{self.receipt}
    pub closed spec fn delivery(&self)->Option<(owned::Label,Vec<u8>)>{self.delivered}
    pub closed spec fn worker(&self)->owned::Ready<K,H>{self.after@}
    pub closed spec fn reply(&self)->Option<owned::Reply<D>>{self.answer@}
}

/// At this schedule the service returns from its request/response I/O, the client
/// returns from its receive/receipt I/O, then the service reads its own receipt.
pub fn returned<'run,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler,D:nk::Primitives,
    T:Hash,I:Io,J:Io,R:Io>(cert:owned::SourceAuthorized<'run,S,K,H>,ticket:owned::ExternalTicket<'run,D>,
    service:&mut I,client:&mut J,ack:&mut R)->(out:Result<K,H,D>)
    requires cert.valid(),ticket.ticket().minted(),
    ensures ({
        let w=cert.finished().worker();let t=ticket.ticket();let after=out.worker();
        &&& after.producer().calls()!=w.producer().calls() ==> ticket.context()==cert.finished().address().0
            && final(service).received()==old(service).received()+effects::frame(t.sealed())
            && owned::invocation(w,t,t.sealed(),after.producer())
        &&& out.receipt_result().is_some()==out.reply().is_some()
        &&& match out.reply(){
            None=>out.delivery().is_none() && *final(client)==*old(client) && *final(ack)==*old(ack),
            Some(a)=>{
                let digest=T::digest(a.encrypted());
                &&& owned::released(w,t,t.sealed(),after.producer(),a)
                &&& final(service).observed()==old(service).observed()+effects::frame(a.encrypted())
                &&& effects::extension(old(client).observed(),final(client).observed(),effects::frame(digest@))
                &&& final(ack).observed()==old(ack).observed()
                &&& (out.receipt_result()==Some(true))==(final(ack).received()==old(ack).received()+effects::frame(digest@))
                &&& out.delivery() matches Some((who,record)) ==> who==t.who() && record@==a.authorized()
                    && confined_boundary::records::response_valid(record@,t.owner_id(),w.limits().1 as usize)
                    && final(client).received()==old(client).received()+effects::frame(a.encrypted())
                    && final(client).observed()==old(client).observed()+effects::frame(digest@)
            },
        }
    }),
{
    let (reply,after)=cert.relay_registered::<I,D,T>(ticket,service);
    let Some((wait,peer))=reply else{return Result{delivered:None,receipt:None,after,answer:Ghost(None)};};
    let answer=Ghost(Some(peer.answer()));
    let delivered=peer.receive(client);
    let received=wait.accept(ack);
    Result{delivered,receipt:Some(received),after,answer}
}
}
