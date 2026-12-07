//! Composition of checked evidence/offer binding with the checked handshakes.
//! Cryptographic peer authentication still relies on Noise and attestation.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::{client,server,policy,handshake};
#[cfg(verus_keep_ghost)]
use crate::composition::Transport;
verus! {
/// The actual request capability's transport key/prologue is the one approved
/// by the authenticated offer for this exact client policy and challenge. The
/// request method's outgoing postcondition therefore uses this same endpoint.
pub proof fn approved_application_endpoint<P:client::Primitives,T:Transport>(
    expected:policy::Policy,encoded:Seq<u8>,challenge:&[u8;32],client:client::Established<T>)
    requires client.valid(),client::approval_matches::<P>(expected,encoded,challenge,client.approval()),
    ensures client.transport().endpoint()==handshake::Endpoint::Client,
        client.transport().session().key@==encoded.subrange(4,36),
        client.transport().session().binding==P::digest(crate::preimage::binding_input(challenge,
            &client.transport().session().key,&P::digest(crate::preimage::deployment_input(expected.deployment)))),
        P::authenticated(encoded.subrange(176,encoded.len() as int),client.approval().claims),
        client::approved_claims(expected,&client.approval().deployment,client.approval().claims,&client.approval().binding),
{
    client.endpoint_binding();
    assert(client.approval().deployment@ =~= expected.deployment@);
}

/// A client accepting this server's exact offer for the same challenge and
/// deployment selects the same key/prologue as the server's actual responder.
/// Both sides subsequently preserve this identity into transport and every
/// authenticated application operation. Hash algorithms must agree; collision
/// resistance is needed separately against substituted identities.
pub proof fn approved_peers_share_session<C:client::Primitives,S:server::Primitives>(
    expected:policy::Policy,challenge:&[u8;32],encoded:Seq<u8>,first:Seq<u8>,
    client:client::Accepted<C::Handshake>,server:server::Started<S::Handshake>,
    request:u32,response:u32)
    requires client::accepted::<C>(expected,encoded,challenge,client,first),
        server::bound::<S>(server,challenge,expected.deployment,request,response),
        server.encoded(encoded),
        forall|input:Seq<u8>| C::digest(input)==S::digest(input),
    ensures client.session()==server.session(),
{
    client::accepted_binding::<C>(expected,encoded,challenge,client,first);
    server::offered_binding::<S>(server,challenge,expected.deployment,request,response,encoded);
    assert(client.session().key==server.session().key);
}
/// Link the postconditions of both successful completion calls. Under the Noise
/// primitive's transcript/key agreement premise these are the corresponding
/// initial transport states; application operations preserve this identity.
pub proof fn completed_peers_match<C:client::Primitives,S:server::Primitives,
    CT:Transport,ST:Transport>(expected:policy::Policy,challenge:&[u8;32],encoded:Seq<u8>,
    first:Seq<u8>,second:Seq<u8>,client:client::Accepted<C::Handshake>,
    server:server::Started<S::Handshake>,request:u32,response:u32,ct:CT,st:ST)
    requires client::accepted::<C>(expected,encoded,challenge,client,first),
        server::bound::<S>(server,challenge,expected.deployment,request,response),server.encoded(encoded),
        forall|input:Seq<u8>| C::digest(input)==S::digest(input),
        ct.session()==client.session(),ct.endpoint()==handshake::Endpoint::Client,
        st.session()==server.session(),st.endpoint()==handshake::Endpoint::Server,
        ct.transcript()==seq![first,second],st.transcript()==seq![first,second],
        ct.sent()==Seq::<Seq<u8>>::empty(),ct.received()==Seq::<Seq<u8>>::empty(),
        st.sent()==Seq::<Seq<u8>>::empty(),st.received()==Seq::<Seq<u8>>::empty(),
    ensures handshake::matching(ct,st),ct.sent().len()==0,ct.received().len()==0,
        st.sent().len()==0,st.received().len()==0,
{
    approved_peers_share_session::<C,S>(expected,challenge,encoded,first,client,server,request,response);
}

}
