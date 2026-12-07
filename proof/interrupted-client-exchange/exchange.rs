use vstd::prelude::*;
use crate::{attested_client_session as auth,composition::{Handler,Transport},duplex_response as duplex,
    effects::{self,frame,prefix,Hash,Error},handshake,interrupted_client_frames as frames,
    interrupted_service_response::{self as service,Phase,Attempt},monitored_client_session as monitored,
    monitored_session_owner as owner, nitro_client::{Authority,Initiator}, noise_nk::{self as nk,Channel,Primitives},
    offer,owned_duplex_session::{self as owned,Streams,ClientSuccess,IssuerHistory},owned_noise_exchange as noise,
    policy,preimage,receipt_gate as gate,receipt_owner_signing as issuer,receipt_registry_law as law,server,
    signing_registry as registry,source_transport_handoff::Pair,traffic,Completion};

verus! {
/// The cuts may have unrelated initial stream offsets. Only bytes consumed in
/// this endpoint call must have occurred in the other endpoint's writes.
pub open spec fn relayed(c:Streams,s:Streams)->bool {
    prefix(s.received.skip(s.rx.len() as int),c.sent.skip(c.tx.len() as int))
    && prefix(c.received.skip(c.rx.len() as int),s.sent.skip(s.tx.len() as int))
}

pub open spec fn hashes<N:Initiator,P:server::Primitives,T:Transport>(nonce:&[u8;32],
    key:&[u8;32],e:duplex::Exchange<T>)->bool {
    let dp=preimage::deployment_input(&e.deployment);
    let bp=preimage::binding_input(nonce,key,&P::digest(dp));
    N::digest(dp)==P::digest(dp) && N::digest(bp)==P::digest(bp)
}

pub open spec fn result<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,
    D:Hash,O:IssuerHistory,P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,a:Attempt<Channel<S>>,before:&H,after:&H)->bool {
    let h=c.history();let r=c.request();let e=a.exchange;let approved=h.origin.approved;
    let rows=r.cut.oracle.issuer_rows();let epochs=issuer::epochs(rows,rows.len() as int);
    &&& e.challenge==r.nonce && e.offer==h.origin.offer && e.deployment==approved.deployment
    &&& handshake::matching(h.send,e.transport) && handshake::matching(h.receive,e.transport)
    &&& e.transport.session().key==approved.key && e.transport.session().binding==approved.binding
    &&& P::issued(e.offer.skip(176),approved.binding)
    &&& e.request_cipher==h.encrypted_request && e.request==h.request && e.request.skip(9)==r.body
    &&& e.response_cipher==h.encrypted_response && e.response==h.response
    &&& e.request_cipher==traffic::seal(h.send.send_key(),e.request)
    &&& traffic::open(e.transport.receive_key(),e.request_cipher)==Some(e.request)
    &&& e.response_cipher==traffic::seal(e.transport.send_key(),e.response)
    &&& traffic::open(h.send.receive_key(),e.response_cipher)==Some(e.response)
    &&& a.written==frame(e.response_cipher) && prefix(a.receipt_wire,frame(h.receipt))
    &&& h.receipt==D::digest(e.response_cipher)@ && e.receipt==P::digest(e.response_cipher)@
    &&& match a.phase {
        Phase::WriteStopped=>a.receipt_wire.len()==0,
        Phase::ReadStopped(err,_)=>err==Error::Io && a.receipt_wire.len()<36,
        Phase::InvalidReceipt(bytes)=>bytes==h.receipt && h.receipt!=e.receipt,
        Phase::Confirmed=>h.receipt==e.receipt && a.receipt_wire==frame(h.receipt),
    }
    &&& after.calls()==before.calls().push((r.body,e.produced,e.completion))
    &&& before.allowed(r.body,e.produced,e.completion) && e.completion is Complete
    &&& e.completion->Complete_0==c.output().len() && c.output()==e.produced.take(c.output().len() as int)
    &&& monitored::session_approval::<A,N>(h.origin,&r.nonce,r.cut.now,r.cut.log)
    &&& owned::supported(&h.origin.authority,r.cut) ==> (
        (exists|i:int| #[trigger] owned::owns_transport(epochs,i,e,approved.claims.measurement@))
        || owned::exception::<A,N,O>(&h.origin.authority,r.cut,r.nonce,approved))
}

/// Apply the existing decision-time result to this service's response-attempt
/// transport, independent of how the subsequent write and receipt read ended.
proof fn epoch<A:Authority,N:Initiator,D:Hash,O:IssuerHistory,T:Transport>(
    c:&ClientSuccess<A,N,D,O>,e:duplex::Exchange<T>)
    requires c.valid(),owned::supported(&c.history().origin.authority,c.request().cut),
        e.challenge==c.request().nonce,e.transport.session().key==c.history().origin.approved.key,
        e.deployment==c.history().origin.approved.deployment,
    ensures ({let h=c.history();let r=c.request();let a=h.origin.approved;let rows=r.cut.oracle.issuer_rows();
        let epochs=issuer::epochs(rows,rows.len() as int);
        (exists|i:int| #[trigger] owned::owns_transport(epochs,i,e,a.claims.measurement@))
        || owned::exception::<A,N,O>(&h.origin.authority,r.cut,r.nonce,a)
    }),
{
    let h=c.history();let r=c.request();let p=c.at_port();let a=h.origin.approved;
    let rows=r.cut.oracle.issuer_rows();let epochs=issuer::epochs(rows,rows.len() as int);
    let expected=policy::Policy{platform:b"aws-nitro-enclaves-v1",measurement:&h.origin.decoded.measurement,
        deployment:&h.origin.decoded.deployment};
    owner::issuer_owner::<A,N,O>(&h.origin.authority,&p,expected,h.origin.offer,&r.nonce,a,r.cut.now,r.cut.log,rows);
    law::monitor_projection(&h.origin.authority,owner::id(),issuer::events(rows));
    registry::table_correspondence(&h.origin.authority,owner::id(),issuer::events(rows));
    assert(gate::good_owner(epochs,r.nonce,a) || owned::exception::<A,N,O>(&h.origin.authority,r.cut,r.nonce,a));
    if gate::good_owner(epochs,r.nonce,a){owned::transfer_epoch(epochs,r.nonce,a,e);}
}

proof fn one_receipt(wire:Seq<u8>,receipt:Seq<u8>,value:Seq<u8>)
    requires wire==frame(value),prefix(wire,frame(receipt)),receipt.len()==32,
    ensures value==receipt,
{
    reveal_with_fuel(duplex::pack,2);
    let x=seq![value];let y=seq![receipt];
    assert(x.skip(1) =~= Seq::empty());assert(y.skip(1) =~= Seq::empty());
    assert(duplex::pack(x) =~= frame(value));assert(duplex::pack(y) =~= frame(receipt));
    frames::frame_prefix(x,y);assert(y.take(1) =~= y);
}

proof fn short_read(err:Error,wire:Seq<u8>,buf:Seq<u8>,receipt:Seq<u8>)
    requires buf.len()==32,receipt.len()==32,prefix(wire,frame(receipt)),(err==Error::Io || err==Error::Protocol),
        effects::frame_read(Err(err),wire,buf,32),
    ensures err==Error::Io && wire.len()<36,
{
    if wire.len()>=4 {
        assert(wire.take(4) =~= offer::word_bytes(32u32));
        assert(offer::word(offer::word_bytes(32u32),0)==32) by(compute);
        assert(offer::word(wire,0)==32);
    }
}

pub proof fn authorized<C:Primitives,S:Primitives,K:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,
    D:Hash,O:IssuerHistory,P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,a:Attempt<Channel<S>>,before:&H,after:&H,maximum:u32,s:Streams,
    flushes:Seq<Seq<u8>>,flushes_after:Seq<Seq<u8>>,returned:Result<(),Error>,pair:&Pair<K>)
    requires c.valid(),service::attempted::<P,H>(a,before,after,maximum,s.tx,s.sent,s.rx,s.received,flushes,flushes_after,returned),
        relayed(c.request().bytes,s),hashes::<N,P,Channel<S>>(&c.request().nonce,&c.history().origin.approved.key,a.exchange),
        pair.valid(),noise::slots(pair,c.history().send,a.exchange.transport),
        noise::algorithms(c.history().send,a.exchange.transport,a.exchange.request_cipher,a.exchange.response_cipher),
    ensures result::<C,S,A,N,D,O,P,H>(c,a,before,after),
{
    let h=c.history();let r=c.request();let b=r.bytes;let e=a.exchange;let ap=h.origin.approved;
    let rx=seq![h.origin.offer,h.send.transcript()[1],h.encrypted_response];
    let tx=seq![r.nonce@,h.send.transcript()[0],h.encrypted_request,h.receipt];
    let reads=seq![e.challenge@,e.transport.transcript()[0],e.request_cipher];
    let writes=duplex::to_client(e);
    frames::three_layout(rx);frames::four_layout(tx);frames::three_layout(reads);frames::three_layout(writes);
    reveal(auth::authentic);
    h.send.interrupted_flight_lengths();
    h.send.packet_operations(h.encrypted_request,h.request);
    assert(traffic::admitted(h.send.endpoint(),h.request.len()));
    assert(h.encrypted_request==traffic::seal(h.send.send_key(),h.request));
    traffic::first_packet(h.send.send_key(),h.request);
    assert(duplex::pack(tx).len()<=u32::MAX);
    assert(b.sent.skip(b.tx.len() as int) =~= duplex::pack(tx));
    assert(b.received.skip(b.rx.len() as int) =~= duplex::pack(rx));
    assert(s.received.skip(s.rx.len() as int) =~= duplex::pack(reads)+a.receipt_wire);
    assert(s.sent.skip(s.tx.len() as int) =~= frame(writes[0])+frame(writes[1])+a.written);
    frames::exchange(tx,rx,reads,writes,a.written,a.receipt_wire);
    assert(h.send.transcript() =~= e.transport.transcript());
    assert(e.challenge =~= r.nonce);
    assert forall|i:int| 0<=i<4 implies #[trigger] ap.deployment@[i]@==e.deployment@[i]@ by {
        assert(e.deployment@[i]@==e.offer.subrange(36+32*i,68+32*i));
        assert(i==0 || i==1 || i==2 || i==3);
    }
    assert forall|i:int| 0<=i<4 implies #[trigger] e.deployment@[i]==ap.deployment@[i] by {
        assert(e.deployment@[i] =~= ap.deployment@[i]);
    }
    assert(e.deployment@ =~= ap.deployment@);
    assert(e.deployment =~= ap.deployment);
    assert(ap.key =~= e.transport.session().key);
    assert(handshake::matching(h.send,e.transport));
    assert(handshake::matching(h.receive,e.transport));
    pair.keys();
    traffic::same_key(h.send,e.transport,e.request_cipher);
    traffic::same_key(e.transport,h.send,e.response_cipher);
    assert(e.transport.incoming(e.request_cipher)==Some(h.request));
    assert(h.receive.incoming(h.encrypted_response)==h.send.incoming(h.encrypted_response));
    assert(traffic::admitted(e.transport.endpoint(),e.response.len()));
    assert(h.receive.incoming(h.encrypted_response)==Some(e.response));
    e.transport.packet_operations(e.response_cipher,e.response);
    traffic::first_packet(e.transport.send_key(),e.response);
    match e.completion {
        Completion::Complete(n)=>{assert(c.output() =~= e.produced.take(n as int));}
        _=>{}
    }
    match a.phase {
        Phase::Confirmed => one_receipt(a.receipt_wire,h.receipt,e.receipt),
        Phase::InvalidReceipt(value) => one_receipt(a.receipt_wire,h.receipt,value),
        Phase::ReadStopped(err,buf)=>short_read(err,a.receipt_wire,buf,h.receipt),
        Phase::WriteStopped=>{},
    }
    if owned::supported(&h.origin.authority,r.cut){epoch(c,e);}
}

/// The handler, stream offsets, flushes, and return value here all come from
/// one ordinary returning service call. A linked witness selects its encrypted
/// emission; the private channels are the two actual members of the pair.
pub proof fn on_pair<K: Primitives, A: Authority, N: Initiator<Handshake=nk::Handshake<K>>,
    D: Hash, O: IssuerHistory, P: server::Primitives<Handshake=nk::Handshake<K>>, H: Handler>(
    c: &ClientSuccess<A,N,D,O>, s: &service::ServiceReturn<P,H>, a: Attempt<Channel<K>>, pair: &Pair<K>,
)
    requires
        c.valid(), s.valid(), service::linked::<P,H>(a,s.data()), pair.valid(),
        c.history().send==pair.client(), a.exchange.transport==pair.server(),
        relayed(c.request().bytes, Streams{
            tx:s.data().tx, sent:s.data().tx_after, rx:s.data().rx, received:s.data().rx_after,
        }),
        hashes::<N,P,Channel<K>>(&c.request().nonce,&c.history().origin.approved.key,a.exchange),
        noise::algorithms(c.history().send,a.exchange.transport,a.exchange.request_cipher,a.exchange.response_cipher),
    ensures result::<K,K,A,N,D,O,P,H>(c,a,&s.data().before,&s.data().after),
{
    let d=s.data();
    let streams=Streams{tx:d.tx,sent:d.tx_after,rx:d.rx,received:d.rx_after};
    authorized::<K,K,K,A,N,D,O,P,H>(c,a,&d.before,&d.after,d.maximum,streams,
        d.flushes,d.flushes_after,d.result,pair);
}
}
