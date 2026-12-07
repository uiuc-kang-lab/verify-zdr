use vstd::prelude::*;
use crate::{composition::{self,Handler,Transport},duplex_response as duplex,effects::{self,Error,frame,ServerTransport},
            handshake,offer,preimage,server,records};

verus! {
pub enum Phase {
    WriteStopped,
    ReadStopped(Error,Seq<u8>),
    InvalidReceipt(Seq<u8>),
    Confirmed,
}
pub struct Attempt<T:Transport> {
    pub exchange:duplex::Exchange<T>,
    pub written:Seq<u8>,
    pub receipt_wire:Seq<u8>,
    pub phase:Phase,
}

// The digest names the comparison the service would make. Its evaluation need
// not occur when the response write or receipt read returns early.
pub open spec fn sealed<P:server::Primitives,H:Handler>(
    e:duplex::Exchange<ServerTransport<P>>,before:&H,after:&H,maximum:u32,
)->bool {
    let t=e.transport;
    &&& duplex::pack(duplex::to_server(e)).len()<=u32::MAX && duplex::pack(duplex::to_client(e)).len()<=u32::MAX
    &&& maximum<=61440 && offer::valid(e.offer) && duplex::wire_deployment(e.offer,e.deployment)
    &&& t.endpoint()==handshake::Endpoint::Server && t.transcript().len()==2
    &&& t.session().key@==e.offer.subrange(4,36)
    &&& t.session().binding==P::digest(preimage::binding_input(&e.challenge,&t.session().key,
                    &P::digest(preimage::deployment_input(&e.deployment))))
    &&& P::issued(e.offer.skip(176),t.session().binding)
    &&& t.sent().len()==0 && t.received().len()==0
    &&& 25<=e.request_cipher.len()<=61465 && 26<=e.response_cipher.len()<=61466
    &&& t.incoming(e.request_cipher)==Some(e.request) && t.outgoing(e.response_cipher,e.response)
    &&& before.allowed(e.request.skip(9),e.produced,e.completion)
    &&& after.calls()==before.calls().push((e.request.skip(9),e.produced,e.completion))
    &&& composition::response_for(e.request,e.produced,e.completion,e.response,maximum as usize)
    &&& e.receipt==P::digest(e.response_cipher)@
}

pub proof fn reference<P:server::Primitives,H:Handler>(
    e:duplex::Exchange<ServerTransport<P>>,before:&H,after:&H,maximum:u32,tx:Seq<u8>,rx:Seq<u8>,
)
    requires sealed::<P,H>(e,before,after,maximum),
    ensures duplex::observed::<P,H>(e,before,after,maximum,tx,tx+duplex::pack(duplex::to_client(e)),
        rx,rx+duplex::pack(duplex::to_server(e))),
{}

pub open spec fn attempted<P:server::Primitives,H:Handler>(
    a:Attempt<ServerTransport<P>>, before:&H, after:&H, maximum:u32,
    tx:Seq<u8>,tx_after:Seq<u8>,rx:Seq<u8>,rx_after:Seq<u8>,
    flushes:Seq<Seq<u8>>,flushes_after:Seq<Seq<u8>>,result:Result<(),Error>,
)->bool {
    let e=a.exchange;
    let offered=tx+frame(e.offer);
    let handshake=offered+frame(e.transport.transcript()[1]);
    let incoming=((rx+frame(e.challenge@))+frame(e.transport.transcript()[0]))+frame(e.request_cipher);
    let flushed=flushes.push(offered).push(handshake);
    &&& sealed::<P,H>(e,before,after,maximum)
    &&& tx_after==handshake+a.written && effects::prefix(a.written,frame(e.response_cipher))
    &&& rx_after==incoming+a.receipt_wire
    &&& match a.phase {
        Phase::WriteStopped => result==Err(Error::Io) && a.receipt_wire.len()==0 && flushes_after==flushed,
        _ => a.written==frame(e.response_cipher) && flushes_after==flushed.push(tx_after),
    }
    &&& match a.phase {
        Phase::WriteStopped=>true,
        Phase::ReadStopped(err,buffer)=>result==Err(err) && buffer.len()==32
            && (err==Error::Io || err==Error::Protocol)
            && effects::frame_read(Err(err),a.receipt_wire,buffer,32),
        Phase::InvalidReceipt(bytes)=>result==Err(Error::Protocol) && 0<bytes.len()<=32
            && a.receipt_wire==frame(bytes) && bytes!=e.receipt,
        Phase::Confirmed=>result==Ok(()) && a.receipt_wire==frame(e.receipt),
    }
}

pub proof fn actual_write(base:Seq<u8>,after:Seq<u8>,bytes:Seq<u8>)
    requires effects::extension(base,after,bytes),
    ensures after==base+after.skip(base.len() as int), effects::prefix(after.skip(base.len() as int),bytes),
{
    let n=choose|n:int| 0<=n<=bytes.len() && after==base+bytes.take(n);
    assert(after.skip(base.len() as int) =~= bytes.take(n));
}

pub proof fn actual_read(result:Result<usize,Error>,base:Seq<u8>,after:Seq<u8>,buffer:Seq<u8>)
    requires exists|wire:Seq<u8>| after==base+wire && effects::frame_read(result,wire,buffer,32),
    ensures after==base+after.skip(base.len() as int), effects::frame_read(result,after.skip(base.len() as int),buffer,32),
{
    let wire=choose|wire:Seq<u8>| after==base+wire && effects::frame_read(result,wire,buffer,32);
    assert(after.skip(base.len() as int) =~= wire);
}

pub open spec fn recorded<P:server::Primitives,H:Handler>(
    a:Attempt<ServerTransport<P>>, events:Seq<effects::Emission<ServerTransport<P>>>,deployment:[[u8;32];4],
    before:&H,after:&H,maximum:u32,tx:Seq<u8>,tx_after:Seq<u8>,rx:Seq<u8>,rx_after:Seq<u8>,
    flushes:Seq<Seq<u8>>,flushes_after:Seq<Seq<u8>>,result:Result<(),Error>,
)->bool {
    let e=a.exchange;
    &&& e.deployment==deployment && events.len()==3 && events[2] is Encrypted
    &&& e.transport==events[2]->Encrypted_before && e.offer==events[0].bytes()
    &&& e.transport.transcript()[1]==events[1].bytes() && e.response_cipher==events[2].bytes() && e.response==events[2]->Encrypted_plaintext
    &&& attempted::<P,H>(a,before,after,maximum,tx,tx_after,rx,rx_after,flushes,flushes_after,result)
}
pub proof fn publish<P:server::Primitives,H:Handler>(
    a:Attempt<ServerTransport<P>>, events:Seq<effects::Emission<ServerTransport<P>>>,deployment:[[u8;32];4],
    before:&H,after:&H,maximum:u32,tx:Seq<u8>,tx_after:Seq<u8>,rx:Seq<u8>,rx_after:Seq<u8>,
    flushes:Seq<Seq<u8>>,flushes_after:Seq<Seq<u8>>,result:Result<(),Error>,
)
    requires a.exchange.deployment==deployment && events.len()==3 && events[2] is Encrypted
        && a.exchange.transport==events[2]->Encrypted_before && a.exchange.offer==events[0].bytes()
        && a.exchange.transport.transcript()[1]==events[1].bytes() && a.exchange.response_cipher==events[2].bytes()
        && a.exchange.response==events[2]->Encrypted_plaintext,
        attempted::<P,H>(a,before,after,maximum,tx,tx_after,rx,rx_after,flushes,flushes_after,result),
    ensures exists|z:Attempt<ServerTransport<P>>| #[trigger] recorded::<P,H>(z,events,deployment,before,after,maximum,
        tx,tx_after,rx,rx_after,flushes,flushes_after,result),
{
    assert(recorded::<P,H>(a,events,deployment,before,after,maximum,tx,tx_after,rx,rx_after,flushes,flushes_after,result));
}
}
