//! Exact distance on independently weighted stopped application histories.
use crate::{distance as d,history_distance as hd,joint as j,prefix_distance as pd,
    record_stopped_game as g};
use vstd::prelude::*;

verus! {
// The two arms may assign different weights and have different supports.
// Coalescing identical views sums their mass independently in each arm.
pub proof fn exact<K,A,O>(s:spec_fn(K,nat)->A,k:K,b:hd::Bins<j::History<g::Compact<O>>>)
    requires d::left_total(b)>0,d::right_total(b)>0,
    ensures ({
        let full=|h:j::History<g::Compact<O>>| g::expand_env(s,k,h);
        let id=|h:j::History<g::Compact<O>>| h;
        d::variation(pd::group(b,full))==d::variation(pd::group(b,id))
    }),
{
    let full=|h:j::History<g::Compact<O>>| g::expand_env(s,k,h);
    let id=|h:j::History<g::Compact<O>>| h;
    let forget=|h:j::History<g::Full<A,O>>| g::erase_env(h);
    assert forall|i:int| 0<=i<b.len() implies forget(full((#[trigger] b[i]).view))==id(b[i].view)
        by {g::inverse(s,k,b[i].view);}
    pd::coarsen(b,full,id,forget);
    pd::coarsen(b,id,full,full);
}

// Both cuts are at public times. Each arm ends at the same instruction
// count and each marginal progress law agrees. Only the joint law varies.
pub open spec fn two_cuts(k:nat)->Seq<d::Bin<(nat,nat)>> {
    seq![
        d::Bin{view:(k,k+2),left:1,right:0},
        d::Bin{view:(k,k+3),left:0,right:1},
        d::Bin{view:(k+1,k+2),left:0,right:1},
        d::Bin{view:(k+1,k+3),left:1,right:0},
    ]
}

pub proof fn marginal_limit(k:nat,end:nat,test:d::Test<nat>)
    requires end>=k+3,
    ensures ({
        let b=two_cuts(k);
        let first=|v:(nat,nat)| test(v.0);
        let second=|v:(nat,nat)| test(v.1);
        &&& d::left_yes(b,first)==d::right_yes(b,first)
        &&& d::left_yes(b,second)==d::right_yes(b,second)
        &&& d::variation(b)==1real
        &&& forall|i:int| 0<=i<4 ==> (#[trigger] b[i]).view.0 < b[i].view.1 <= end
    }),
{
    let b=two_cuts(k);
    reveal_with_fuel(crate::adaptive_law::sum,5);
    assert(b.drop_last() =~= b.take(3));
    assert(b.take(3).drop_last() =~= b.take(2));
    assert(b.take(2).drop_last() =~= b.take(1));
    assert(b.take(1).drop_last() =~= Seq::<d::Bin<(nat,nat)>>::empty());
    assert(d::left_total(b)==2 && d::right_total(b)==2);
    let test_both=|v:(nat,nat)| v.1==v.0+2;
    assert(d::left_yes(b,test_both)==2 && d::right_yes(b,test_both)==0);
    assert(d::distinct(b)) by {
        assert forall|i:int,j:int| 0<=i<j<4 implies (#[trigger] b[i]).view!=(#[trigger] b[j]).view by {
            if i==0 {} else if i==1 {}
            if j==1 {} else if j==2 {}
        }
    }
    d::normalized_total_variation(b);
    assert((2real/2real)==1real && (0real/2real)==0real) by(nonlinear_arith);
    assert(d::gap(b,test_both)==1real);
    assert(d::gap(b,test_both)<=d::variation(b));
}
}
