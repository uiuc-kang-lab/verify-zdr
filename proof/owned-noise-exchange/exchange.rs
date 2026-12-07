use vstd::prelude::*;
use crate::{attested_client_session as session, composition::{Handler,Transport},
    effects::Hash, handshake, monitored_client_session as monitored, nitro_client::{Authority, Initiator},
    noise_nk::{self as nk,Channel,Primitives}, owned_duplex_session::{self as owned, ClientSuccess,IssuerHistory,ServiceSuccess},
    preimage, receipt_owner_signing, server, source_transport_handoff::Pair, traffic, duplex_response as duplex};

verus! {
pub open spec fn slots<C:Primitives,S:Primitives,K:Primitives>(
    pair:&Pair<K>,client:Channel<C>,service:Channel<S>)->bool {
    &&& client.send_key()==pair.client().send_key()
    &&& client.receive_key()==pair.client().receive_key()
    &&& service.send_key()==pair.server().send_key()
    &&& service.receive_key()==pair.server().receive_key()
}

pub open spec fn algorithms<C:Primitives,S:Primitives>(
    client:Channel<C>,service:Channel<S>,request:Seq<u8>,response:Seq<u8>)->bool {
    &&& traffic::sending(client) && traffic::receiving(service,request)
    &&& traffic::sending(service) && traffic::receiving(client,response)
}

pub open spec fn hashes<A:Authority,N:Initiator,D:Hash,O:IssuerHistory,P:server::Primitives,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,s:&ServiceSuccess<P,H>)->bool {
    let d=s.data().e.deployment;let a=c.history().origin.approved;
    let dp=preimage::deployment_input(&d);let bp=preimage::binding_input(&c.request().nonce,&a.key,&P::digest(dp));
    N::digest(dp)==P::digest(dp) && N::digest(bp)==P::digest(bp)
}

/// Every statement refers to the returned capabilities, including the actual
/// issuer snapshot stored at the approval and the actual handler before/after.
pub open spec fn result<C:Primitives,S:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,
    D:Hash,O:IssuerHistory,P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,s:&ServiceSuccess<P,H>)->bool {
    let h=c.history();let r=c.request();let d=s.data();let e=d.e;
    let epochs0=r.cut.oracle.issuer_rows();
    let epochs=receipt_owner_signing::epochs(epochs0,epochs0.len() as int);
    &&& handshake::matching(h.send,e.transport) && handshake::matching(h.receive,e.transport)
    &&& e.offer==h.origin.offer && e.challenge==r.nonce && e.deployment==h.origin.approved.deployment
    &&& e.transport.session().key==h.origin.approved.key && e.transport.session().binding==h.origin.approved.binding
    &&& P::issued(e.offer.skip(176),e.transport.session().binding)
    &&& duplex::compatible(h.send,e.transport,e.request_cipher)
    &&& duplex::compatible(e.transport,h.receive,e.response_cipher)
    &&& e.request==h.request && h.request.skip(9)==r.body && e.request_cipher==h.encrypted_request
    &&& e.response==h.response && e.response_cipher==h.encrypted_response
    &&& e.response_cipher==s.events()[2].bytes() && e.response==s.events()[2]->Encrypted_plaintext
    &&& e.request_cipher==traffic::seal(h.send.send_key(),h.request)
    &&& traffic::open(e.transport.receive_key(),e.request_cipher)==Some(h.request)
    &&& e.response_cipher==traffic::seal(e.transport.send_key(),e.response)
    &&& traffic::open(h.send.receive_key(),e.response_cipher)==Some(e.response)
    &&& h.receive.incoming(e.response_cipher)==Some(e.response)
    &&& e.receipt==h.receipt && e.receipt==D::digest(e.response_cipher)@ && e.receipt==P::digest(e.response_cipher)@
    &&& d.after.calls()==d.before.calls().push((r.body,e.produced,e.completion)) && d.before.allowed(r.body,e.produced,e.completion)
    &&& e.completion is Complete && e.completion->Complete_0==c.output().len()
    &&& c.output()==e.produced.take(c.output().len() as int)
    &&& monitored::session_approval::<A,N>(h.origin,&r.nonce,r.cut.now,r.cut.log)
    &&& owned::supported(&h.origin.authority,r.cut) ==> (
        (exists|i:int| #[trigger] owned::owns_transport(epochs,i,e,h.origin.approved.claims.measurement@))
        || owned::exception::<A,N,O>(&h.origin.authority,r.cut,r.nonce,h.origin.approved))
}

pub proof fn completed<C:Primitives,S:Primitives,K:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<C>>,
    D:Hash,O:IssuerHistory,P:server::Primitives<Handshake=nk::Handshake<S>>,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,s:&ServiceSuccess<P,H>,pair:&Pair<K>)
    requires c.valid(),s.valid(),owned::relayed(c.request().bytes,s.data().bytes),hashes(c,s),
        pair.valid(),slots(pair,c.history().send,s.data().e.transport),
        algorithms(c.history().send,s.data().e.transport,s.data().e.request_cipher,s.data().e.response_cipher),
    ensures result(c,s),
{
    let h=c.history();let r=c.request();let d=s.data();let e=d.e;
    pair.keys();
    traffic::same_key(h.send,e.transport,e.request_cipher);
    traffic::same_key(e.transport,h.send,e.response_cipher);
    assert(h.receive.incoming(e.response_cipher)==h.send.incoming(e.response_cipher));
    assert(duplex::compatible(e.transport,h.receive,e.response_cipher));
    owned::completed(c,s);
    reveal(session::authentic);
    assert(traffic::admitted(h.send.endpoint(),h.request.len()));
    assert(traffic::admitted(e.transport.endpoint(),e.response.len()));
    h.send.packet_operations(e.request_cipher,h.request);
    e.transport.packet_operations(e.response_cipher,e.response);
    assert(e.request_cipher==traffic::seal(h.send.send_key(),h.request));
    assert(e.response_cipher==traffic::seal(e.transport.send_key(),e.response));
    traffic::first_packet(h.send.send_key(),h.request);
    traffic::first_packet(e.transport.send_key(),e.response);
}

/// When the captured initial channels are the two members of the same honest
/// Pair, their four local slot associations follow by substitution.
pub proof fn exact<K:Primitives,A:Authority,N:Initiator<Handshake=nk::Handshake<K>>,
    D:Hash,O:IssuerHistory,P:server::Primitives<Handshake=nk::Handshake<K>>,H:Handler>(
    c:&ClientSuccess<A,N,D,O>,s:&ServiceSuccess<P,H>,pair:&Pair<K>)
    requires c.valid(),s.valid(),owned::relayed(c.request().bytes,s.data().bytes),hashes(c,s),pair.valid(),
        c.history().send==pair.client(),s.data().e.transport==pair.server(),
        algorithms(c.history().send,s.data().e.transport,s.data().e.request_cipher,s.data().e.response_cipher),
    ensures result(c,s),
{
    completed(c,s,pair);
}
}
