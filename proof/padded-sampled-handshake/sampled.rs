//! One successful honest start identified by its three raw seed tickets.
use vstd::prelude::*;
use confined_boundary::noise_encoding as enc;
use crate::{continuation as c,duplex,experiment::{Group,Point},finite,first,noise,odh_traffic as o,
    probability::Population,reduction as h,second_mix as m,split_law as s,tickets as t,traffic_keys};
verus! {
pub struct Context {
    pub binding:spec_fn(Point)->h::Bytes,
    pub resume:spec_fn(first::Powers,h::Bytes,h::Bytes)->duplex::Context,
}
pub open spec fn caller(xs:spec_fn(nat)->Context,j:nat)->o::Caller {
    let x=xs(j/t::width());
    o::Caller{binding:x.binding,resume:x.resume,ephemeral:t::exponent(j%t::width())}
}
pub struct Writes {
    pub first:h::Bytes,pub ck1:h::Bytes,pub h1:h::Bytes,pub second:h::Bytes,pub ck2:h::Bytes,pub h2:h::Bytes,
}
pub open spec fn pubkey(public:t::Public,raw:h::Bytes)->Point {public(enc::clamp_model(raw))}
pub open spec fn matches<P:noise::Primitives>(public:t::Public,shared:t::Shared,a:h::Bytes,b:h::Bytes,e:h::Bytes)->bool {
    let client=pubkey(public,a);let service=pubkey(public,b);
    &&& P::public_model(a)==client@ && P::public_model(b)==service@ && P::public_model(e)==pubkey(public,e)@
    &&& P::dh_model(a,service@)==Some(shared(enc::clamp_model(a),service)@)
    &&& P::dh_model(e,client@)==Some(shared(enc::clamp_model(e),client)@)
}
pub open spec fn written<P:noise::Primitives>(x:Context,client:Point,service:Point,a:h::Bytes,e:h::Bytes,w:Writes)->bool {
    let prior=P::sha(P::sha(noise::protocol_model()+(x.binding)(service))+service@);
    &&& noise::write_relation::<P>(noise::protocol_model(),prior,a,service@,w.first,w.ck1,w.h1)
    &&& noise::write_relation::<P>(w.ck1,w.h1,e,client@,w.second,w.ck2,w.h2)
}
/// The inputs are the actual raw bytes supplied at this one start. Ranking
/// them preserves all discarded clamp bits and includes the caller's weight.
pub proof fn reached<P:noise::Primitives>(base:Population,public:t::Public,shared:t::Shared,
    equivalent:spec_fn(Point,Point)->bool,xs:spec_fn(nat)->Context,i:nat,a:h::Bytes,b:h::Bytes,e:h::Bytes,w:Writes)
    requires i<base.contexts,base.h==m::mac::<P>(),a.len()==32,b.len()==32,e.len()==32,
        matches::<P>(public,shared,a,b,e),written::<P>(xs(i),pubkey(public,a),pubkey(public,b),a,e,w),
    ensures ({
        let g=t::group(public,shared,equivalent);let q=t::with_contexts(base,g);
        let u=finite::rank(b)*t::width()+finite::rank(a);let j=i*t::width()+finite::rank(e);
        let x=caller(xs,j);let n=q.setup(u).public().names;let p=first::honest(q,u);
        let z=o::flight::<P>(g,x,n,p.1);let second=m::derive(m::mac::<P>(),p.0,z.input);
        &&& u<q.samples*q.samples && j<q.contexts && (q.weight)(j)==(base.weight)(i)
        &&& n==(pubkey(public,a),pubkey(public,b)) && z.public==P::public_model(e)
        &&& z.input==shared(enc::clamp_model(e),pubkey(public,a))@
        &&& w.ck1==p.0 && w.first==o::packet::<P>(x,n,p.1) && w.h1==z.prior
        &&& w.ck2==second.0 && w.second==m::flight::<P>(z.public,z.prior,second)
        &&& forall|bit:bool| #[trigger] o::vote::<P>(g,x,n,bit)(p)==
            traffic_keys::trial((xs(i).resume)(n,w.first,w.second),bit,s::derive(m::mac::<P>(),w.ck2))
    }),
{
    hide(traffic_keys::trial);hide(m::derive);hide(first::honest);hide(o::packet);
    finite::byte_roundtrip(a);finite::byte_roundtrip(b);finite::byte_roundtrip(e);
    let ta=finite::rank(a);let tb=finite::rank(b);let te=finite::rank(e);
    let g=t::group(public,shared,equivalent);let q=t::with_contexts(base,g);
    let u=tb*t::width()+ta;let j=i*t::width()+te;let x=caller(xs,j);
    t::three(base,g,i,ta,tb,te);t::honest(base,public,shared,equivalent,ta,tb,te);
    assert(q.setup(u)==t::sampler(base,g).setup(u));
    let n=q.setup(u).public().names;
    assert(n==(pubkey(public,a),pubkey(public,b)));
    assert(x.resume==xs(i).resume && x.binding==xs(i).binding);
    assert(x.ephemeral==t::exponent(te));
    o::reached::<P>(q,u,x,a,e,w.first,w.ck1,w.h1,w.second,w.ck2,w.h2);
    let p=first::honest(q,u);let z=o::flight::<P>(g,x,n,p.1);let second=m::derive(m::mac::<P>(),p.0,z.input);
    assert(c::context::<P>(z,second.1)==(xs(i).resume)(n,w.first,w.second));
}
}
