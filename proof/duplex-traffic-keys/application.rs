use vstd::prelude::*;
use crate::{attested_client_session as client, composition::{Handler,Transport},
    duplex_response::{self,Exchange}, effects::Hash, nitro_client::{Authority,Initiator},
    noise_nk::{self as nk,Channel,Primitives}, preimage, server, source_transport_handoff::Pair, traffic};

verus! {

pub proof fn completed<C:Primitives, S:Primitives, K:Primitives, A:Authority,
    N:Initiator<Handshake=nk::Handshake<C>>, D:Hash,
    P:server::Primitives<Handshake=nk::Handshake<S>>, H:Handler>(
    pair:&Pair<K>, h:client::History<A,Channel<C>>, e:Exchange<Channel<S>>,
    policy:Seq<u8>, nonce:&[u8;32], body:Seq<u8>, output:Seq<u8>, old_handler:&H,new_handler:&H,maximum:u32,
    client_tx:Seq<u8>,client_tx_after:Seq<u8>,client_rx:Seq<u8>,client_rx_after:Seq<u8>,
    server_tx:Seq<u8>,server_tx_after:Seq<u8>,server_rx:Seq<u8>,server_rx_after:Seq<u8>,
)
    requires
        client::delivered::<A,N,D>(h,policy,nonce,body,output,client_tx,client_tx_after,client_rx,client_rx_after),
        duplex_response::observed::<P,H>(e,old_handler,new_handler,maximum,server_tx,server_tx_after,server_rx,server_rx_after),
        client_tx_after.skip(client_tx.len() as int)==server_rx_after.skip(server_rx.len() as int),
        client_rx_after.skip(client_rx.len() as int)==server_tx_after.skip(server_tx.len() as int),
        N::digest(preimage::deployment_input(&e.deployment))==P::digest(preimage::deployment_input(&e.deployment)),
        N::digest(preimage::binding_input(nonce,&h.origin.approved.key,&P::digest(preimage::deployment_input(&e.deployment))))
            == P::digest(preimage::binding_input(nonce,&h.origin.approved.key,&P::digest(preimage::deployment_input(&e.deployment)))),
        pair.valid(),
        h.send.send_key()==pair.client().send_key(), h.send.receive_key()==pair.client().receive_key(),
        e.transport.send_key()==pair.server().send_key(), e.transport.receive_key()==pair.server().receive_key(),
        traffic::sending(h.send), traffic::receiving(e.transport,e.request_cipher),
        traffic::sending(e.transport), traffic::receiving(h.send,e.response_cipher),
    ensures
        e.request==h.request, e.response==h.response, e.receipt==h.receipt,
        e.request_cipher==h.encrypted_request, e.response_cipher==h.encrypted_response,
        e.challenge==*nonce, e.offer==h.origin.offer, e.deployment==h.origin.approved.deployment,
        new_handler.calls()==old_handler.calls().push((body,e.produced,e.completion)),
        old_handler.allowed(body,e.produced,e.completion), e.completion is Complete,
        e.completion->Complete_0==output.len(), output==e.produced.take(output.len() as int),
{
    pair.keys();
    traffic::same_key(h.send,e.transport,e.request_cipher);
    traffic::same_key(e.transport,h.send,e.response_cipher);
    assert(h.receive.incoming(e.response_cipher)==h.send.incoming(e.response_cipher));
    assert(duplex_response::compatible(e.transport,h.receive,e.response_cipher));
    duplex_response::completed::<A,N,D,P,H>(h,e,policy,nonce,body,output,old_handler,new_handler,maximum,
        client_tx,client_tx_after,client_rx,client_rx_after,server_tx,server_tx_after,server_rx,server_rx_after);
}
}
