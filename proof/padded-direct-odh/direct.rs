//! Direct first target only. No side classification or arbitrary peer DH is observable.
use vstd::prelude::*;
use crate::{experiment as e,first,product,finite,reduction as k,probability::Population};
verus! {
// Operations needed to interpret honest exponent tickets as RFC public keys and DH.
pub open spec fn represented(p:Population)->bool {
    &&& p.samples>0
    &&& forall|u:nat|u<p.samples*p.samples ==> {
        let s=#[trigger] p.setup(u);let keys=s.keys;let names=s.public().names;
        let z=p.group.shared(keys);
        &&& z==(p.group.dh)(keys.b,names.0)
        &&& (p.group.encode)(z).len()==32
    }
    &&& forall|key:k::Bytes,msg:k::Bytes|key.len()==32 ==> #[trigger] (p.h)(key,msg).len()==32
}
// All seven experiment variants run the same single direct query. The only group
// values given to the policy, vote or oracle are the two names and the encoded
// honest target. In particular neither the equivalence predicate nor a related-DH
// oracle needs to agree between the implementations.
pub proof fn one(s:e::Setup,h:k::Hmac,d:k::Bytes,g:k::Game,i:nat)
    requires s.t==1,s.s==0,
    ensures ({
        let shared=(s.group.encode)(s.group.shared(s.keys));
        let result=e::target(h,shared,d,g)(0,first::initial()@);
        s.transcript(h,d,g,first::policy(i))==seq![(e::Command::Target(first::initial()),e::Reply::Answer(result))]
    }),
{
    reveal_with_fuel(e::PublicGame::run,2);
    let z=(s.group.encode)(s.group.shared(s.keys));
    let v=e::target(h,z,d,g)(0,first::initial()@);
    assert(s.transcript(h,d,g,first::policy(i)) =~= seq![(e::Command::Target(first::initial()),e::Reply::Answer(v))]);
}
pub proof fn same(left:e::Setup,right:e::Setup,h:k::Hmac,d:k::Bytes,g:k::Game,i:nat)
    requires left.t==1,left.s==0,right.t==1,right.s==0,
        (left.group.encode)(left.group.shared(left.keys))==(right.group.encode)(right.group.shared(right.keys)),
    ensures left.transcript(h,d,g,first::policy(i))==right.transcript(h,d,g,first::policy(i)),
{
    one(left,h,d,g,i);one(right,h,d,g,i);
}
pub proof fn finite_bound(base:Population,v:first::Vote)
    requires represented(first::experiment(base,v)),
    ensures ({
        let p=first::experiment(base,v);
        k::gap(k::space(1)*product::direct(p,v,true),product::unused()*product::direct(p,v,false))<=
            p.residual()+k::gap(p.votes(k::Game::ExpandReal(0)),p.votes(k::Game::ExpandRF(0)))
    })
{
    let p=first::experiment(base,v);
    first::endpoint(base,v,true);first::endpoint(base,v,false);
    product::law(p,v,true);product::law(p,v,false);
    p.complete();
    reveal_with_fuel(finite::sum,2);
}
}
