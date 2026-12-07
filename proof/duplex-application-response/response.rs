use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::{
    attested_client_session as client, composition::{self, Handler, Transport},
    effects::{self, frame, Hash}, handshake, nitro_client::{Authority, Initiator},
    offer, preimage, server, Completion,
};
verus! {

// This entire description is erased. The server assigns the fields from the
// values of its one actual invocation, including its original handler's log.
pub struct Exchange<T: Transport> {
    pub transport: T,
    pub challenge: [u8;32],
    pub deployment: [[u8;32];4],
    pub offer: Seq<u8>,
    pub request_cipher: Seq<u8>,
    pub request: Seq<u8>,
    pub produced: Seq<u8>,
    pub completion: Completion,
    pub response: Seq<u8>,
    pub response_cipher: Seq<u8>,
    pub receipt: Seq<u8>,
}

pub open spec fn pack(frames: Seq<Seq<u8>>) -> Seq<u8> decreases frames.len() {
    if frames.len()==0 { Seq::empty() }
    else { frame(frames.first()) + pack(frames.skip(1)) }
}

pub open spec fn to_server<T:Transport>(e:Exchange<T>) -> Seq<Seq<u8>> {
    seq![e.challenge@,e.transport.transcript()[0],e.request_cipher,e.receipt]
}

pub open spec fn to_client<T:Transport>(e:Exchange<T>) -> Seq<Seq<u8>> {
    seq![e.offer,e.transport.transcript()[1],e.response_cipher]
}

pub open spec fn wire_deployment(w:Seq<u8>,d:[[u8;32];4])->bool {
    forall|i:int| 0<=i<4 ==> #[trigger] d@[i]@==w.subrange(36+32*i,68+32*i)
}

pub open spec fn observed<P:server::Primitives,H:Handler>(
    e:Exchange<effects::ServerTransport<P>>,old_handler:&H,new_handler:&H,maximum:u32,
    tx:Seq<u8>,tx_after:Seq<u8>,rx:Seq<u8>,rx_after:Seq<u8>,
)->bool {
    let t=e.transport;
    &&& tx_after==tx+pack(to_client(e)) && rx_after==rx+pack(to_server(e))
    &&& pack(to_server(e)).len()<=u32::MAX && pack(to_client(e)).len()<=u32::MAX
    &&& maximum<=61440
    &&& offer::valid(e.offer) && wire_deployment(e.offer,e.deployment)
    &&& t.endpoint()==handshake::Endpoint::Server && t.transcript().len()==2
    &&& t.session().key@==e.offer.subrange(4,36)
    &&& t.session().binding==P::digest(preimage::binding_input(&e.challenge,&t.session().key,
                    &P::digest(preimage::deployment_input(&e.deployment))))
    &&& P::issued(e.offer.skip(176),t.session().binding)
    &&& t.sent().len()==0 && t.received().len()==0
    &&& 25<=e.request_cipher.len()<=61465 && 26<=e.response_cipher.len()<=61466
    &&& t.incoming(e.request_cipher)==Some(e.request) && t.outgoing(e.response_cipher,e.response)
    &&& new_handler.calls()==old_handler.calls().push((e.request.skip(9),e.produced,e.completion))
    &&& old_handler.allowed(e.request.skip(9),e.produced,e.completion)
    &&& composition::response_for(e.request,e.produced,e.completion,e.response,maximum as usize)
    &&& e.receipt==P::digest(e.response_cipher)@
}

// Equality of bytes in a relay segment suffices for frame equality even if
// the two trace collectors had different amounts of data before this session.
proof fn word_injective(x:u32,y:u32)
    requires offer::word_bytes(x)==offer::word_bytes(y),
    ensures x==y,
{
    assert(((x>>24) as u8)==((y>>24) as u8));
    assert(((x>>16) as u8)==((y>>16) as u8));
    assert(((x>>8) as u8)==((y>>8) as u8));
    assert((x as u8)==(y as u8));
    assert(x==y) by(bit_vector)
        requires ((x>>24) as u8)==((y>>24) as u8), ((x>>16) as u8)==((y>>16) as u8),
                 ((x>>8) as u8)==((y>>8) as u8), (x as u8)==(y as u8);
}

pub proof fn frames_equal(xs:Seq<Seq<u8>>,ys:Seq<Seq<u8>>)
    requires pack(xs)==pack(ys), pack(ys).len()<=u32::MAX,
    ensures xs==ys,
    decreases xs.len(),
{
    if xs.len()==0 || ys.len()==0 {
        assert(xs =~= ys);
    } else {
        let a=xs.first(); let b=ys.first();
        assert(pack(xs).take(4) =~= offer::word_bytes(a.len() as u32));
        assert(pack(ys).take(4) =~= offer::word_bytes(b.len() as u32));
        word_injective(a.len() as u32,b.len() as u32);
        assert(a.len()==b.len());
        assert(a =~= pack(xs).subrange(4,4+a.len() as int));
        assert(b =~= pack(ys).subrange(4,4+b.len() as int));
        assert(pack(xs.skip(1)) =~= pack(xs).skip(4+a.len() as int));
        assert(pack(ys.skip(1)) =~= pack(ys).skip(4+b.len() as int));
        frames_equal(xs.skip(1),ys.skip(1));
        assert(xs =~= seq![a]+xs.skip(1));
        assert(ys =~= seq![b]+ys.skip(1));
    }
}

pub proof fn three(a:Seq<u8>,b:Seq<u8>,c:Seq<u8>)
    ensures pack(seq![a,b,c])==frame(a)+frame(b)+frame(c),
{
    let xs=seq![a,b,c];
    assert(xs.skip(1) =~= seq![b,c]); assert(seq![b,c].skip(1) =~= seq![c]);
    assert(seq![c].skip(1) =~= Seq::<Seq<u8>>::empty());
    reveal_with_fuel(pack,4);
    assert(pack(xs) =~= frame(a)+frame(b)+frame(c));
}

pub proof fn four(a:Seq<u8>,b:Seq<u8>,c:Seq<u8>,d:Seq<u8>)
    ensures pack(seq![a,b,c,d])==frame(a)+frame(b)+frame(c)+frame(d),
{
    assert(seq![a,b,c,d].skip(1) =~= seq![b,c,d]);
    three(b,c,d);
    assert(pack(seq![a,b,c,d]) =~= frame(a)+frame(b)+frame(c)+frame(d));
}

// This is a Noise primitive premise about opposite directions at the first
// traffic counters. Frame equality, session/transcript identity, and equality
// of the application values are proved by the caller theorem.
pub open spec fn compatible<X:Transport,Y:Transport>(sender:X,receiver:Y,c:Seq<u8>)->bool {
    forall|p:Seq<u8>| #[trigger] sender.outgoing(c,p) &&
        (if sender.endpoint()==handshake::Endpoint::Client {9<=p.len()<=61449} else {10<=p.len()<=61450})
        ==> receiver.incoming(c)==Some(p)
}

pub proof fn completed<A:Authority,N:Initiator,D:Hash,P:server::Primitives,H:Handler>(
    h:client::History<A,client::Channel<A,N>>, e:Exchange<effects::ServerTransport<P>>,
    policy:Seq<u8>,nonce:&[u8;32],body:Seq<u8>,output:Seq<u8>,old_handler:&H,new_handler:&H,maximum:u32,
    client_tx:Seq<u8>,client_tx_after:Seq<u8>,client_rx:Seq<u8>,client_rx_after:Seq<u8>,
    server_tx:Seq<u8>,server_tx_after:Seq<u8>,server_rx:Seq<u8>,server_rx_after:Seq<u8>,
)
    requires
        client::delivered::<A,N,D>(h,policy,nonce,body,output,client_tx,client_tx_after,client_rx,client_rx_after),
        observed::<P,H>(e,old_handler,new_handler,maximum,server_tx,server_tx_after,server_rx,server_rx_after),
        client_tx_after.skip(client_tx.len() as int)==server_rx_after.skip(server_rx.len() as int),
        client_rx_after.skip(client_rx.len() as int)==server_tx_after.skip(server_tx.len() as int),
        N::digest(preimage::deployment_input(&e.deployment))==P::digest(preimage::deployment_input(&e.deployment)),
        N::digest(preimage::binding_input(nonce,&h.origin.approved.key,&P::digest(preimage::deployment_input(&e.deployment))))
            == P::digest(preimage::binding_input(nonce,&h.origin.approved.key,&P::digest(preimage::deployment_input(&e.deployment)))),
        handshake::matching(h.send,e.transport) ==> compatible(h.send,e.transport,e.request_cipher),
        handshake::matching(h.receive,e.transport) ==> compatible(e.transport,h.receive,e.response_cipher),
    ensures
        handshake::matching(h.send,e.transport) && handshake::matching(h.receive,e.transport),
        e.challenge==*nonce && e.offer==h.origin.offer && e.deployment==h.origin.approved.deployment,
        e.request_cipher==h.encrypted_request && e.request==h.request,
        e.response_cipher==h.encrypted_response && e.response==h.response,
        e.receipt==h.receipt && e.receipt==D::digest(e.response_cipher)@,
        new_handler.calls()==old_handler.calls().push((body,e.produced,e.completion)),
        old_handler.allowed(body,e.produced,e.completion),
        e.completion is Complete && e.completion->Complete_0==output.len() && output==e.produced.take(output.len() as int),
{
    let first=h.send.transcript()[0]; let second=h.send.transcript()[1];
    let outbound=seq![nonce@,first,h.encrypted_request,h.receipt];
    let inbound=seq![h.origin.offer,second,h.encrypted_response];
    four(nonce@,first,h.encrypted_request,h.receipt);
    three(h.origin.offer,second,h.encrypted_response);
    assert(client_tx_after.skip(client_tx.len() as int) =~= pack(outbound));
    assert(client_rx_after.skip(client_rx.len() as int) =~= pack(inbound));
    assert(server_rx_after.skip(server_rx.len() as int) =~= pack(to_server(e)));
    assert(server_tx_after.skip(server_tx.len() as int) =~= pack(to_client(e)));
    frames_equal(outbound,to_server(e)); frames_equal(inbound,to_client(e));
    assert(h.send.transcript() =~= e.transport.transcript());
    assert(e.challenge =~= *nonce);
    reveal(client::authentic);
    let a=h.origin.approved;
    assert forall|i:int| 0<=i<4 implies #[trigger] a.deployment@[i]@==e.deployment@[i]@ by {
        assert(e.deployment@[i]@==e.offer.subrange(36+32*i,68+32*i));
        assert(i==0 || i==1 || i==2 || i==3);
    }
    assert forall|i:int| 0<=i<4 implies #[trigger] e.deployment@[i]==a.deployment@[i] by {
        assert(e.deployment@[i] =~= a.deployment@[i]);
    }
    assert(e.deployment@ =~= a.deployment@);
    assert(e.deployment =~= a.deployment);
    assert(a.key =~= e.transport.session().key);
    assert(handshake::matching(h.send,e.transport));
    assert(handshake::matching(h.receive,e.transport));
    assert(e.transport.incoming(e.request_cipher)==Some(h.request));
    assert(h.receive.incoming(h.encrypted_response)==Some(e.response));
    match e.completion {
        Completion::Complete(n) => {
            assert(output =~= e.produced.take(n as int));
        },
        _ => {},
    }
}
}
