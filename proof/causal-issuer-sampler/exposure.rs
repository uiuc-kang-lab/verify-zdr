// Exact-key tables can cover only previously configured challenge values.
pub mod issuer_sampler_exposure {
use super::*;
use issuance_coupling::Log;
use issuance_refinement::Return;
use public_context::Claim;
use public_issuer_sampler::{self as ps,Row,Table};
use confined_boundary::challenge_sampling as fair;
verus! {

proof fn found(rows:Seq<Row>,h:Log,c:Claim,i:int)
    requires ps::index(rows,h,Some(c))==Some(i),
    ensures 0<=i<rows.len(),ps::log(rows[i].prefix@)==h,rows[i].claim==c,
    decreases rows.len(),
{
    if rows.len()>0 && !ps::fits(rows.last(),h,Some(c)) {
        found(rows.drop_last(),h,c,i);
        assert(rows.drop_last()[i]==rows[i]);
    }
}

pub open spec fn ranks(t:Table)->Seq<nat> {
    t.rows@.map(|_:int,row:Row|fair::rank(row.claim.challenge@))
}
pub proof fn exact_claim(t:Table,h:Log,c:Claim,j:u8)
    requires ps::pick(t.bands(h,c),j as nat)!=Return::Missing,
    ensures exists|i:int| 0<=i<t.rows.len() && (#[trigger] t.rows@[i]).claim==c
           && ps::log(t.rows@[i].prefix@)==h,
        ranks(t).contains(fair::rank(c.challenge@)),
{
    match ps::index(t.rows@,h,Some(c)) {
        None=>{assert(t.bands(h,c).len()==0);},
        Some(i)=>{
            found(t.rows@,h,c,i);
            assert(ranks(t)[i]==fair::rank(c.challenge@));
        }
    }
}

pub open spec fn answered(t:Table,h:Log,query:spec_fn(nat)->(Claim,u8),i:nat)->nat {
    let (c,j)=query(i);
    if ps::pick(t.bands(h,c),j as nat)==Return::Missing {0} else {1}
}

// The table and public prefix are frozen before drawing a fresh 32-byte
// challenge. Even the public query's other fields and ticket may depend on it.
pub proof fn fresh_rank_bound(t:Table,h:Log,query:spec_fn(nat)->(Claim,u8),n:nat)
    requires n<=fair::space(),
        forall|i:nat|i<n ==> (#[trigger] query(i)).0.challenge@==fair::bytes(i,32),
    ensures fair::sum(n,|i:nat|answered(t,h,query,i))<=fair::hits(n,ranks(t)),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;fresh_rank_bound(t,h,query,i);
        let (c,j)=query(i);
        if answered(t,h,query,i)>0 {
            exact_claim(t,h,c,j);
            fair::rank_roundtrip(i,32);
            assert(ranks(t).contains(i));
        }
    }
}

} // verus!
}
