use vstd::prelude::*;
use crate::{composition::{Handler,Transport},duplex_response,effects::{self,Hash,ServerTransport},
    interrupted_service_response::{self as service,Attempt,Phase,ServiceReturn},
    interrupted_client_exchange as exchange,noise_nk::{self as nk,Channel,Primitives},
    owned_noise_exchange as noise,source_transport_handoff::Pair,
    occurrence::{Window,eligible},multiplexed_session_relay as relay,nitro_client::{Authority,Initiator},
    owned_duplex_session::{ClientSuccess,IssuerHistory,Streams},reach,server};

verus! {

pub open spec fn captured(t:Seq<relay::Byte>,w:Window,c:Streams,s:Streams)->bool {
    &&& c.sent.skip(c.tx.len() as int)==relay::delta(t,w.id,true,true,w.start,w.end)
    &&& s.received.skip(s.rx.len() as int)==relay::delta(t,w.id,true,false,w.start,w.end)
    &&& s.sent.skip(s.tx.len() as int)==relay::delta(t,w.id,false,true,w.start,w.end)
    &&& c.received.skip(c.rx.len() as int)==relay::delta(t,w.id,false,false,w.start,w.end)
}

pub open spec fn server_streams<P:server::Primitives,H:Handler>(s:&ServiceReturn<P,H>)->Streams {
    let d=s.data(); Streams{tx:d.tx,sent:d.tx_after,rx:d.rx,received:d.rx_after}
}

pub open spec fn attempt<P:server::Primitives,H:Handler>(s:&ServiceReturn<P,H>)->Attempt<ServerTransport<P>> {
    choose|a:Attempt<ServerTransport<P>>| #[trigger] service::linked::<P,H>(a,s.data())
}

pub proof fn released<A:Authority,N:Initiator,D:Hash,O:IssuerHistory,P:server::Primitives,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,s:&ServiceReturn<P,H>,t:Seq<relay::Byte>,w:Window,
)
    requires c.valid(),s.valid(),s.represents_report(),relay::legal(t),eligible(t,w),captured(t,w,c.request().bytes,server_streams(s)),
    ensures crate::occurrence::offset(t,w)>=relay::reads(t.take(w.start),w.id,false).len(),
        exists|i:int,j:int| #[trigger] crate::occurrence::terminal(t,w,i,j),
        service::linked::<P,H>(attempt(s),s.data()),
        effects::prefix(s.data().rx_after.skip(s.data().rx.len() as int),c.request().bytes.sent.skip(c.request().bytes.tx.len() as int)),
        effects::prefix(c.request().bytes.received.skip(c.request().bytes.rx.len() as int),s.data().tx_after.skip(s.data().tx.len() as int)),
{
    let b=c.request().bytes; let d=s.data(); let h=c.history();
    let frames=seq![h.origin.offer,h.send.transcript()[1],h.encrypted_response];
    relay::peer_prefixes(t,w.id,w.start,w.end);
    duplex_response::three(frames[0],frames[1],frames[2]);
    assert(b.received.skip(b.rx.len() as int) =~= duplex_response::pack(frames));
    assert(duplex_response::pack(frames).len()>0);
    relay::prefix_history(t.take(w.end),w.start,w.id,false,false);
    assert(t.take(w.end).take(w.start) =~= t.take(w.start));
    crate::occurrence::terminal_write(t,w);
    reach::third(frames,d.tx,d.tx_after,d.events);
    s.response_attempt();
}


/// Classify the ordinary return using just the count of consumed receipt bytes
/// and the two endpoint digest values on the same encrypted response.
pub open spec fn outcome(result:Result<(),effects::Error>,wire:Seq<u8>,client:Seq<u8>,server:Seq<u8>)->bool {
    &&& wire.len()<=36
    &&& (result is Ok) == (wire.len()==36 && client==server)
    &&& (result==Err(effects::Error::Io)) == (wire.len()<36)
    &&& (result==Err(effects::Error::Protocol)) == (wire.len()==36 && client!=server)
}

pub proof fn handler<C:Primitives,S:Primitives,K:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,
    D:Hash,O:IssuerHistory,P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,s:&ServiceReturn<P,H>,t:Seq<relay::Byte>,w:Window,pair:&Pair<K>,
)
    requires c.valid(),s.valid(),s.represents_report(),relay::legal(t),eligible(t,w),captured(t,w,c.request().bytes,server_streams(s)),
        pair.valid(),({
            let e=attempt(s).exchange;let h=c.history();
            &&& exchange::hashes::<N,P,Channel<S>>(&c.request().nonce,&h.origin.approved.key,e)
            &&& noise::slots(pair,h.send,e.transport)
            &&& noise::algorithms(h.send,e.transport,e.request_cipher,e.response_cipher)
        }),
    ensures ({
        let a=attempt(s);let h=c.history();let d=s.data();
        &&& service::linked::<P,H>(a,d)
        &&& exchange::result::<C,S,A,N,D,O,P,H>(c,a,&d.before,&d.after)
        &&& outcome(d.result,a.receipt_wire,h.receipt,a.exchange.receipt)
        &&& exists|i:int,j:int| #[trigger] crate::occurrence::terminal(t,w,i,j)
            && t[i].value==h.encrypted_response.last() && t[j].value==h.encrypted_response.last()
    }),
{
    released(c,s,t,w);
    let a=attempt(s);let d=s.data();let h=c.history();
    exchange::authorized::<C,S,K,A,N,D,O,P,H>(c,a,&d.before,&d.after,d.maximum,server_streams(s),
        d.flushes,d.flushes_after,d.result,pair);
    let b=c.request().bytes;
    assert(b.received.skip(b.rx.len() as int).last()==h.encrypted_response.last());
    let segment=relay::delta(t,w.id,false,false,w.start,w.end);
    assert(segment.last()==relay::reads(t.take(w.end),w.id,false).last());
    let (i,j)=choose|i:int,j:int| crate::occurrence::terminal(t,w,i,j);
    assert(t[j].value==h.encrypted_response.last());
    match a.phase {
        Phase::WriteStopped=>{},Phase::ReadStopped(_,_)=>{},Phase::InvalidReceipt(_)=>{},Phase::Confirmed=>{},
    }
}

pub proof fn distinct_releases<A:Authority,N:Initiator,D:Hash,O:IssuerHistory,P:server::Primitives,H:Handler>(
    first:&ClientSuccess<A,N,D,O>,first_service:&ServiceReturn<P,H>,x:Window,
    second:&ClientSuccess<A,N,D,O>,second_service:&ServiceReturn<P,H>,y:Window,t:Seq<relay::Byte>,
)
    requires first.valid(),first_service.valid(),first_service.represents_report(),
        second.valid(),second_service.valid(),second_service.represents_report(),relay::legal(t),
        eligible(t,x),captured(t,x,first.request().bytes,server_streams(first_service)),
        eligible(t,y),captured(t,y,second.request().bytes,server_streams(second_service)),
        x.id!=y.id || x.end<=y.start,
    ensures x.id!=y.id || crate::occurrence::offset(t,x)<crate::occurrence::offset(t,y),
        exists|i:int,j:int| #[trigger] crate::occurrence::terminal(t,x,i,j),
        exists|i:int,j:int| #[trigger] crate::occurrence::terminal(t,y,i,j),
{
    released(first,first_service,t,x);
    released(second,second_service,t,y);
    crate::occurrence::distinct(t,x,y);
}

}
