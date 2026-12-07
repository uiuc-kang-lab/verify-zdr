//! Follow the order's actual approval through the issuer row to the enrolled Noise session.
use crate::{fresh_publication::Trace,offer_guard,provider_origin,selected_provider::Port};
use confined_boundary::{client::Primitives,preimage};
use ideal_port_boundary::noise_nk;
use issued_outputs::{issued_public,RawPort};
use owned_application::Order;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {
pub open spec fn common_digest<C:Primitives,P:noise_nk::Primitives>()->bool {
    forall|v:Seq<u8>| (#[trigger] C::digest(v))@==P::sha(v)
}

pub proof fn approved<'p,'a,'b,C:Primitives,P:noise_nk::Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool>(
    e:Trace<'p,'a,'b,C,Port<P,G>,R,X,F>,o:Order)
    requires provider_origin::consecutive(e,o),common_digest::<C,P>(),
        e.key.0.0.seats().len()>0,e.key.0.0.seats()[0].account() is Active,
    ensures ({
        let port=e.result.0.0.hub().clients().run().relay().oracle().lower().provider();
        &&& port.enrolled().is_some()
        &&& port.enrolled().unwrap().session().key==o.approval().key
        &&& port.enrolled().unwrap().session().binding==o.approval().binding
    }),
{
    let before=e.key.0.0;let after=e.result.0.0;
    before.active_order_handshake(0);
    let clients=before.hub().clients();let d=clients.approvals()[o.ep().attempt as int];
    clients.origin(o.ep().attempt);
    approved_first::approval_book::source(d.cut,d.index as int);
    let i=d.source().at as int;
    let relay=after.hub().clients().run().relay();let port=relay.oracle().lower().provider();
    issued_public::history(&relay);
    assert(after.log()[i]==before.log()[i] && before.log()[i]==d.cut[i]);
    let body=after.log()[i].2->Ready_0@;
    let row=after.raw()[i];
    assert(issued_outputs::interpret(row.0,row.1).0==issued_outputs::AnswerView::Ready(body));
    assert(row.0.value==issued_inputs::tuple(after.log()[i].1));
    match row.1 {Some(issued_outputs::Reply::Context(_,issued_outputs::Issued::Ready(_,w)))=>{
        assert(w@.skip(4)==body);
    },_=>{}}
    port.guarded_offer(i);
    let session=port.enrolled().unwrap().session();
    assert(offer_guard::matches::<P>(session,d.nonce@,body));
    assert(body.take(172)==d.body.take(172));
    assert forall|j:int| 0<=j<172 implies body[j]==d.body[j] by {assert(body.take(172)[j]==d.body.take(172)[j]);}
    assert(body.subrange(4,36) =~= d.body.subrange(4,36));
    assert(body.subrange(36,164) =~= d.body.subrange(36,164));
    let a=d.accepted;
    assert(a.deployment@[0]@+a.deployment@[1]@+a.deployment@[2]@+a.deployment@[3]@ =~= body.subrange(36,164));
    let dh=C::digest(preimage::deployment_input(&a.deployment));
    assert(preimage::binding_input(&d.nonce,&a.key,&dh) =~= preimage::BINDING@+preimage::NOISE@+d.nonce@+body.subrange(4,36)+dh@);
    assert(a.key =~= session.key);
    let di=preimage::deployment_input(&a.deployment);
    assert(di =~= preimage::DEPLOYMENT@+body.subrange(36,164));
    assert(dh@==P::sha(di));
    let bi=preimage::binding_input(&d.nonce,&a.key,&dh);
    assert(a.binding==C::digest(bi));
    assert(a.binding@==P::sha(bi));
    assert(a.binding@==session.binding@);
    assert(a.binding =~= session.binding);
}
}
