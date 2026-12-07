use vstd::prelude::*;
use crate::{
    attested_client_session as client, composition::{Handler, Transport}, duplex_response as duplex,
    effects::{Hash, ServerTransport}, handshake, interrupted_client_frames as frames,
    interrupted_service_response::{self as service, Attempt, ServiceReturn},
    nitro_client::{Authority, Initiator}, noise_nk::{self as nk, Channel, Primitives},
    owned_duplex_session::{ClientSuccess, IssuerHistory}, server, source_transport_handoff::Pair,
    traffic, Completion,
};

verus! {

pub struct Record {
    pub key: Seq<u8>,
    pub ciphertext: Seq<u8>,
    pub plaintext: Seq<u8>,
}

pub struct Records {
    pub outbound: Record,
    pub inbound: Record,
}

pub open spec fn raw_open(r: Record) -> Option<Seq<u8>> {
    traffic::open(r.key,r.ciphertext)
}

pub open spec fn opened(r: Record) -> bool {
    r.key.len() == 32 && raw_open(r) == Some(r.plaintext)
}

pub open spec fn sealed(r: Record) -> bool {
    r.key.len() == 32 && r.ciphertext == traffic::seal(r.key, r.plaintext)
}

proof fn length(r: Record)
    requires sealed(r) || opened(r),
    ensures r.ciphertext.len() == r.plaintext.len() + 16,
{
    if sealed(r) {
        traffic::first_packet(r.key,r.plaintext);
    } else {
        let encrypted = r.ciphertext.take(r.ciphertext.len()-16);
        assert(r.plaintext == traffic::stream(r.key,encrypted));
    }
}

pub open spec fn client_records<C: Primitives, A: Authority, N: Initiator<Handshake=nk::Handshake<C>>,
    D: Hash, O: IssuerHistory>(c: &ClientSuccess<A,N,D,O>) -> Records {
    let h = c.history();
    Records {
        outbound: Record{key:h.send.send_key(), ciphertext:h.encrypted_request, plaintext:h.request},
        inbound: Record{key:h.send.receive_key(), ciphertext:h.encrypted_response, plaintext:h.response},
    }
}

pub open spec fn service_records<S: Primitives>(e: duplex::Exchange<Channel<S>>) -> Records {
    Records {
        outbound: Record{key:e.transport.send_key(), ciphertext:e.response_cipher, plaintext:e.response},
        inbound: Record{key:e.transport.receive_key(), ciphertext:e.request_cipher, plaintext:e.request},
    }
}

pub open spec fn attempt<P: server::Primitives,H: Handler>(s: &ServiceReturn<P,H>) -> Attempt<ServerTransport<P>> {
    choose|a:Attempt<ServerTransport<P>>| #[trigger] service::linked::<P,H>(a,s.data())
}

pub open spec fn response<P: server::Primitives,H: Handler>(s: &ServiceReturn<P,H>) -> Option<Seq<u8>> {
    let events = s.data().events;
    if events.len() == 3 { Some(events[2].bytes()) } else { None }
}

pub open spec fn local<C: Primitives,K: Primitives>(actual:Channel<C>, member:Channel<K>) -> bool {
    &&& actual.send_key() == member.send_key() && actual.receive_key() == member.receive_key()
    &&& actual.session() == member.session() && actual.transcript() == member.transcript()
}

pub open spec fn paired<C: Primitives,S: Primitives,K: Primitives,A: Authority,
    N: Initiator<Handshake=nk::Handshake<C>>,D: Hash,O: IssuerHistory,
    P: server::Primitives<Handshake=nk::Handshake<S>>,H: Handler>(
    c: &ClientSuccess<A,N,D,O>, s: &ServiceReturn<P,H>, pair: &Pair<K>,
) -> bool {
    &&& local(c.history().send,pair.client())
    &&& s.data().events.len() == 3 ==> local(s.data().events[2]->Encrypted_before,pair.server())
}

// Each model agreement concerns just an actual reached operation and its local
// operand; it remains meaningful when the sender and receiver saw different bytes.
pub open spec fn sends<C: Primitives>(t: Channel<C>, p: Seq<u8>) -> bool {
    C::seal_model(t.send_key(),0,Seq::empty(),p) == traffic::seal(t.send_key(),p)
}

pub open spec fn providers<C: Primitives,S: Primitives,A: Authority,
    N: Initiator<Handshake=nk::Handshake<C>>,D: Hash,O: IssuerHistory,
    P: server::Primitives<Handshake=nk::Handshake<S>>,H: Handler>(
    c: &ClientSuccess<A,N,D,O>, s: &ServiceReturn<P,H>,
) -> bool {
    let h = c.history();
    let e = attempt(s).exchange;
    &&& sends(h.send,h.request) && traffic::receiving(h.send,h.encrypted_response)
    &&& s.data().events.len() == 3 ==> sends(e.transport,e.response) && traffic::receiving(e.transport,e.request_cipher)
}

pub open spec fn handler<C: Primitives,S: Primitives,A: Authority,
    N: Initiator<Handshake=nk::Handshake<C>>,D: Hash,O: IssuerHistory,
    P: server::Primitives<Handshake=nk::Handshake<S>>,H: Handler>(
    c: &ClientSuccess<A,N,D,O>, s: &ServiceReturn<P,H>, a: Attempt<Channel<S>>,
) -> bool {
    let e = a.exchange;
    let d = s.data();
    let h = c.history();
    let body = c.request().body;
    &&& service::linked::<P,H>(a,d)
    &&& e.request_cipher == h.encrypted_request && e.response_cipher == h.encrypted_response
    &&& e.request == h.request && e.request.skip(9) == body && e.response == h.response
    &&& d.after.calls() == d.before.calls().push((body,e.produced,e.completion))
    &&& d.before.allowed(body,e.produced,e.completion)
    &&& e.completion is Complete && e.completion->Complete_0 == c.output().len()
    &&& c.output() == e.produced.take(c.output().len() as int)
}

pub open spec fn result<C: Primitives,S: Primitives,K: Primitives,A: Authority,
    N: Initiator<Handshake=nk::Handshake<C>>,D: Hash,O: IssuerHistory,
    P: server::Primitives<Handshake=nk::Handshake<S>>,H: Handler>(
    c: &ClientSuccess<A,N,D,O>, s: &ServiceReturn<P,H>, pair: &Pair<K>,
) -> bool {
    let client = client_records(c);
    let a = attempt(s);
    let peer = service_records(a.exchange);
    let reached = s.data().events.len() == 3;
    &&& sealed(client.outbound) && opened(client.inbound)
    &&& 25 <= client.outbound.ciphertext.len() <= 61465 && 26 <= client.inbound.ciphertext.len() <= 61466
    &&& c.history().receive.incoming(client.inbound.ciphertext) == Some(client.inbound.plaintext)
    &&& client.inbound.key == pair.server().send_key() && client.outbound.key == pair.server().receive_key()
    &&& client.outbound.plaintext.skip(9) == c.request().body && client.inbound.plaintext.skip(10) == c.output()
    &&& reached ==> {
        &&& service::linked::<P,H>(a,s.data())
        &&& sealed(peer.outbound) && opened(peer.inbound)
        &&& peer.outbound.key == client.inbound.key && peer.inbound.key == client.outbound.key
        &&& response(s) == Some(peer.outbound.ciphertext)
        &&& handshake::matching(c.history().send,a.exchange.transport)
    }
    &&& handler(c,s,a)
        || (opened(client.inbound) && Some(client.inbound.ciphertext) != response(s))
        || (reached && opened(peer.inbound) && peer.inbound.ciphertext != client.outbound.ciphertext)
}

/// The verifier can choose any linked service witness. They all describe the
/// same first accepted record and completed handler call on this service's I/O.
pub proof fn same_attempt<P: server::Primitives,H: Handler>(s: &ServiceReturn<P,H>,
    a: Attempt<ServerTransport<P>>, b: Attempt<ServerTransport<P>>)
    requires service::linked::<P,H>(a,s.data()), service::linked::<P,H>(b,s.data()),
    ensures a.exchange.request_cipher == b.exchange.request_cipher, a.exchange.request == b.exchange.request,
        a.exchange.response_cipher == b.exchange.response_cipher, a.exchange.response == b.exchange.response,
        a.exchange.produced == b.exchange.produced, a.exchange.completion == b.exchange.completion,
{
    let d = s.data();
    let x = a.exchange;
    let y = b.exchange;
    let xs = seq![x.challenge@,x.transport.transcript()[0],x.request_cipher];
    let ys = seq![y.challenge@,y.transport.transcript()[0],y.request_cipher];
    frames::three_layout(xs);
    frames::three_layout(ys);
    duplex::four(x.challenge@,x.transport.transcript()[0],x.request_cipher,x.receipt);
    duplex::four(y.challenge@,y.transport.transcript()[0],y.request_cipher,y.receipt);
    let actual = d.rx_after.skip(d.rx.len() as int);
    let first = duplex::pack(xs);
    let second = duplex::pack(ys);
    assert(actual =~= first+a.receipt_wire);
    assert(actual =~= second+b.receipt_wire);
    assert(actual.take(first.len() as int) =~= first);
    assert(actual.take(second.len() as int) =~= second);
    if first.len() <= second.len() {
        assert(actual.take(second.len() as int).take(first.len() as int) =~= actual.take(first.len() as int));
        assert(first =~= second.take(first.len() as int));
        frames::frame_prefix(xs,ys);
        assert(ys.take(3) =~= ys);
    } else {
        assert(actual.take(first.len() as int).take(second.len() as int) =~= actual.take(second.len() as int));
        assert(second =~= first.take(second.len() as int));
        frames::frame_prefix(ys,xs);
        assert(xs.take(3) =~= xs);
    }
    assert(xs == ys);
    assert(d.after.calls().last() == (x.request.skip(9),x.produced,x.completion));
    assert(d.after.calls().last() == (y.request.skip(9),y.produced,y.completion));
}

proof fn completed<C: Primitives,S: Primitives,A: Authority,N: Initiator<Handshake=nk::Handshake<C>>,
    D: Hash,O: IssuerHistory,P: server::Primitives<Handshake=nk::Handshake<S>>,H: Handler>(
    c: &ClientSuccess<A,N,D,O>, s: &ServiceReturn<P,H>, a: Attempt<Channel<S>>,
)
    requires c.valid(), service::linked::<P,H>(a,s.data()),
        sealed(client_records(c).outbound), opened(client_records(c).inbound),
        sealed(service_records(a.exchange).outbound), opened(service_records(a.exchange).inbound),
        a.exchange.transport.receive_key() == c.history().send.send_key(),
        a.exchange.transport.send_key() == c.history().send.receive_key(),
        a.exchange.request_cipher == c.history().encrypted_request, a.exchange.response_cipher == c.history().encrypted_response,
    ensures handler(c,s,a),
{
    let h=c.history();
    let e=a.exchange;
    traffic::first_packet(h.send.send_key(),h.request);
    traffic::first_packet(e.transport.send_key(),e.response);
    assert(e.request == h.request && e.response == h.response);
    match e.completion {
        Completion::Complete(n) => { assert(c.output() =~= e.produced.take(n as int)); }
        _ => {}
    }
}

pub proof fn authorized<C: Primitives,S: Primitives,K: Primitives,A: Authority,
    N: Initiator<Handshake=nk::Handshake<C>>,D: Hash,O: IssuerHistory,
    P: server::Primitives<Handshake=nk::Handshake<S>>,H: Handler>(
    c: &ClientSuccess<A,N,D,O>, s: &ServiceReturn<P,H>, pair: &Pair<K>,
)
    requires c.valid(), s.valid(), pair.valid(), paired(c,s,pair), providers(c,s),
    ensures result(c,s,pair),
{
    let h = c.history();
    let records = client_records(c);
    pair.keys();
    pair.active_handshake();
    h.send.packet_operations(h.encrypted_request,h.request);
    h.send.packet_operations(h.encrypted_response,h.response);
    assert(h.send.incoming(h.encrypted_response) == h.receive.incoming(h.encrypted_response));
    assert(sealed(records.outbound) && opened(records.inbound));
    length(records.outbound);
    length(records.inbound);
    reveal(client::authentic);
    if s.data().events.len() == 3 {
        s.response_attempt();
        let a = attempt(s);
        let e = a.exchange;
        let peer = service_records(e);
        assert(service::linked::<P,H>(a,s.data()));
        e.transport.packet_operations(e.request_cipher,e.request);
        e.transport.packet_operations(e.response_cipher,e.response);
        assert(sealed(peer.outbound) && opened(peer.inbound));
        if e.request_cipher == h.encrypted_request && e.response_cipher == h.encrypted_response {
            completed(c,s,a);
        }
    }
}

pub proof fn exact<K: Primitives,A: Authority,N: Initiator<Handshake=nk::Handshake<K>>,
    D: Hash,O: IssuerHistory,P: server::Primitives<Handshake=nk::Handshake<K>>,H: Handler>(
    c: &ClientSuccess<A,N,D,O>, s: &ServiceReturn<P,H>, pair: &Pair<K>,
)
    requires c.valid(), s.valid(), pair.valid(), providers(c,s), c.history().send == pair.client(),
        s.data().events.len()==3 ==> s.data().events[2]->Encrypted_before == pair.server(),
    ensures result(c,s,pair),
{
    authorized(c,s,pair);
}
}
