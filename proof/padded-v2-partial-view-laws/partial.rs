//! Common certified terminal-view mass under the two original arm denominators.
use crate::{adaptive_law, distance, distance_application as app};
use distance::{Bin, LowerCounts, Test};
use vstd::prelude::*;

verus! {

pub open spec fn overlap<V>(
    bins: Seq<Bin<V>>, left: LowerCounts<V>, right: LowerCounts<V>, l: nat, r: nat,
) -> nat {
    adaptive_law::sum(bins, |b: Bin<V>| {
        let x = left(b.view) * r;
        let y = right(b.view) * l;
        if x <= y { x } else { y }
    })
}

proof fn partition<V>(
    bins: Seq<Bin<V>>, left: LowerCounts<V>, right: LowerCounts<V>, l: nat, r: nat,
)
    requires distance::certified_counts(bins, left, right),
    ensures distance::positive_mass(bins, l, r) + overlap(bins, left, right, l, r)
        <= distance::left_total(bins) * r,
    decreases bins.len(),
{
    if bins.len() > 0 {
        let prefix = bins.drop_last();
        let b = bins.last();
        assert(prefix.len()+1 == bins.len() && b == bins[bins.len()-1]);
        assert forall|i: int| 0 <= i < prefix.len() implies ({
            let row = #[trigger] prefix[i];
            &&& left(row.view) <= row.left
            &&& right(row.view) <= row.right
        }) by { assert(prefix[i] == bins[i]); }
        partition(prefix, left, right, l, r);
        let x = left(b.view) * r;
        let y = right(b.view) * l;
        assert(x <= b.left*r && y <= b.right*l) by(nonlinear_arith)
            requires x == left(b.view)*r, y == right(b.view)*l, left(b.view) <= b.left, right(b.view) <= b.right;
        let credit = if x <= y { x } else { y };
        assert(distance::positive(distance::signed_at(b,l,r)) + credit <= b.left*r);
        let prev = distance::left_total(prefix);
        assert((prev+b.left)*r == prev*r + b.left*r) by(nonlinear_arith);
    }
}

pub proof fn all_tests<V>(bins: Seq<Bin<V>>, left: LowerCounts<V>, right: LowerCounts<V>)
    requires distance::distinct(bins), distance::certified_counts(bins,left,right),
        distance::left_total(bins) > 0, distance::right_total(bins) > 0,
    ensures ({
        let l = distance::left_total(bins);
        let r = distance::right_total(bins);
        let credit = overlap(bins,left,right,l,r);
        let total = distance::denominator(bins);
        let ceiling = distance::arm_rate((total-credit) as nat,total);
        &&& credit <= total
        &&& distance::variation(bins) <= ceiling
        &&& forall|test: Test<V>| -ceiling <= (#[trigger] distance::gap(bins,test)) <= ceiling
    }),
{
    let l = distance::left_total(bins);
    let r = distance::right_total(bins);
    partition(bins,left,right,l,r);
    distance::normalized_total_variation(bins);
    let total = distance::denominator(bins);
    let credit = overlap(bins,left,right,l,r);
    let remaining = (total-credit) as nat;
    let n = total as real;
    let p = distance::numerator(bins) as real;
    assert(l*r > 0) by(nonlinear_arith) requires l > 0, r > 0;
    assert(p/n <= (remaining as real)/n) by(nonlinear_arith)
        requires n > 0real, p <= remaining as real;
}


/// Bound the two original acceptance rates before a terminal test is selected.
pub proof fn original_stopped_tests<X,S,T,Y,R,U,V>(
    deployed: app::Mixture<X,S,T,V>, ideal: app::Mixture<Y,R,U,V>, keys: Seq<V>,
    left: LowerCounts<V>, right: LowerCounts<V>,
)
    requires keys.no_duplicates(), app::mixture_covers(deployed,keys), app::mixture_covers(ideal,keys),
        app::mixture_total(deployed) > 0, app::mixture_total(ideal) > 0,
        distance::certified_counts(app::mixture_bins(deployed,ideal,keys),left,right),
    ensures ({
        let bins = app::mixture_bins(deployed,ideal,keys);
        let l = app::mixture_total(deployed);
        let r = app::mixture_total(ideal);
        let credit = overlap(bins,left,right,l,r);
        let ceiling = distance::arm_rate((l*r-credit) as nat,l*r);
        let delta = |test: Test<V>| distance::arm_rate(app::mixture_votes(deployed,test),l)
            - distance::arm_rate(app::mixture_votes(ideal,test),r);
        &&& credit <= l*r
        &&& forall|test: Test<V>| -ceiling <= (#[trigger] delta(test)) <= ceiling
    }),
{
    let bins = app::mixture_bins(deployed,ideal,keys);
    app::bins_distinct(keys,|v| app::mixture_mass(deployed,v),|v| app::mixture_mass(ideal,v));
    app::weighted_original_score(deployed,ideal,keys,distance::all::<V>());
    all_tests(bins,left,right);
    let l = app::mixture_total(deployed);
    let r = app::mixture_total(ideal);
    let ceiling = distance::arm_rate((l*r-overlap(bins,left,right,l,r)) as nat,l*r);
    let delta = |test: Test<V>| distance::arm_rate(app::mixture_votes(deployed,test),l)
        - distance::arm_rate(app::mixture_votes(ideal,test),r);
    assert forall|test: Test<V>| -ceiling <= (#[trigger] delta(test)) <= ceiling by {
        app::weighted_original_score(deployed,ideal,keys,test);
        assert(delta(test) == distance::gap(bins,test));
    }
}

}
