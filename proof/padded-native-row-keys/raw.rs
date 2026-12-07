//! Name the honest row by its three raw tickets, preserving its context weight.
use vstd::prelude::*;
use confined_boundary::noise_encoding::clamp_model;
use roster::{experiment::Point,finite,noise,probability::Population,product::rows,stopped,two};
use crate::{keys::Row,sampled,tickets as t};
verus! {
pub struct Law {
    pub base:Population,pub public:t::Public,pub shared:t::Shared,pub equivalent:spec_fn(Point,Point)->bool,
    pub contexts:spec_fn(nat)->sampled::Context,pub policy:stopped::Policies,
}
pub open spec fn row(l:Law,c:nat,a:Seq<u8>,b:Seq<u8>,e:Seq<u8>)->Row {
    let p=t::with_contexts(l.base,t::group(l.public,l.shared,l.equivalent));
    let j=c*t::width()+finite::rank(e);let u=finite::rank(b)*t::width()+finite::rank(a);
    Row{start:two::Start{law:p,callers:|i:nat|sampled::caller(l.contexts,i)},policy:l.policy,row:j*rows::width(p)+u}
}
pub proof fn identify(l:Law,c:nat,a:Seq<u8>,b:Seq<u8>,e:Seq<u8>)
    requires c<l.base.contexts,a.len()==32,b.len()==32,e.len()==32,
    ensures ({
        let j=row(l,c,a,b,e);let p=j.start.law;let ar=(l.public)(clamp_model(a));let br=(l.public)(clamp_model(b));
        &&& j.row<rows::size(p) && rows::weight(p,j.row)==(l.base.weight)(c)
        &&& j.names()==(ar,br) && j.responder_ephemeral()==((l.public)(clamp_model(e)))@
        &&& j.es()==((l.shared)(clamp_model(a),br))@ && j.ee()==((l.shared)(clamp_model(e),ar))@
        &&& j.caller().binding==(l.contexts)(c).binding
    }),
{
    finite::byte_roundtrip(a);finite::byte_roundtrip(b);finite::byte_roundtrip(e);
    let ia=finite::rank(a);let ib=finite::rank(b);let ie=finite::rank(e);
    let g=t::group(l.public,l.shared,l.equivalent);let p=t::with_contexts(l.base,g);let w=rows::width(p);
    t::three(l.base,g,c,ia,ib,ie);t::honest(l.base,l.public,l.shared,l.equivalent,ia,ib,ie);
    let j=c*t::width()+ie;let u=ib*t::width()+ia;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((j*w+u) as int,w as int,j as int,u as int);
    assert(j*w+u<p.contexts*w) by(nonlinear_arith) requires u<w,j<p.contexts;
    assert(p.setup(u)==t::sampler(l.base,g).setup(u));
}
// The row's reverse-direction correspondences are still explicit provider obligations.
pub proof fn bindings<P:noise::Primitives>(l:Law,c:nat,a:Seq<u8>,b:Seq<u8>,e:Seq<u8>,i:noise::Initiator<P>,r:noise::Responder<P>)
    requires c<l.base.contexts,a.len()==32,b.len()==32,e.len()==32,i.ephemeral()==a,r.private()==b,
        sampled::matches::<P>(l.public,l.shared,a,b,e),l.base.h==roster::second_mix::mac::<P>(),
        P::dh_model(b,P::public_model(a))==P::dh_model(a,P::public_model(b)),
        P::dh_model(a,P::public_model(e))==P::dh_model(e,P::public_model(a)),
        forall|v:Seq<u8>| #[trigger] P::public_model(v).len()==32,
        forall|v:Seq<u8>| #[trigger] P::public_model(v)==P::public_model(e) ==>
            P::dh_model(v,P::public_model(a))==P::dh_model(e,P::public_model(a)),
    ensures crate::keys::provider(row(l,c,a,b,e),i,r),row(l,c,a,b,e).responder_ephemeral()==P::public_model(e),
{
    identify(l,c,a,b,e);
}
}
