//! Exact recipient transcript distance under independently specified finite laws.
use crate::{adaptive_law as law, distance as d, history_distance as hd, mailbox_pipe as p, prefix_distance};
use vstd::prelude::*;

verus! {

// The reader can condition its policy and final test on its own random
// coins and initial context. Hidden worker and scheduler coins stay in the
// original run. Each arm may use a different type and total tape weight.
pub type View<K,H> = (K,p::History<H>);
pub type Setup<S,C,K,H> = spec_fn((S,Seq<C>)) -> (K,Seq<u8>,p::Driver<H>);
pub type Strategy<K,H> = spec_fn(K) -> p::Reader<H>;

pub open spec fn observe<S,C,K,H>(setup:Setup<S,C,K,H>, strategy:Strategy<K,H>, fuel:nat)
    -> hd::Output<S,C,View<K,H>> {
    |run:(S,Seq<C>)| {
        let (known,body,driver) = setup(run);
        (known,p::transcript(Seq::empty(),0,body,fuel,strategy(known),driver))
    }
}

pub proof fn exact<S,C,R,T,K,H>(left:hd::Runs<S,C>, right:hd::Runs<R,T>,
    actual:Setup<S,C,K,H>, ideal:Setup<R,T,K,H>, strategy:Strategy<K,H>, fuel:nat,
    test:d::Test<View<K,H>>)
    requires hd::total(left)>0, hd::total(right)>0,
    ensures ({
        let x = observe(actual,strategy,fuel);
        let y = observe(ideal,strategy,fuel);
        let bins = hd::collect(right,y,hd::collect(left,x,Seq::empty(),true),false);
        let gap = |f:d::Test<View<K,H>>|
            d::arm_rate(hd::accepted(left,x,f),hd::total(left))
            - d::arm_rate(hd::accepted(right,y,f),hd::total(right));
        let overlap = d::arm_rate(prefix_distance::matched(bins,hd::total(left),hd::total(right)),
                                  d::denominator(bins));
        &&& -d::variation(bins) <= gap(test) <= d::variation(bins) <= 1real
        &&& gap(d::best(bins)) == d::variation(bins)
        &&& d::variation(bins) + overlap == 1real
    }),
{
    let x = observe(actual,strategy,fuel);
    let y = observe(ideal,strategy,fuel);
    let base = hd::collect(left,x,Seq::empty(),true);
    let bins = hd::collect(right,y,base,false);
    hd::counted(left,x,Seq::empty(),true,test);
    hd::counted(right,y,base,false,test);
    let best = d::best(bins);
    hd::counted(left,x,Seq::empty(),true,best);
    hd::counted(right,y,base,false,best);
    d::normalized_total_variation(bins);
    assert(-d::variation(bins) <= d::gap(bins,test) <= d::variation(bins));
    prefix_distance::overlap(bins);
}
// Counts can be certified for only a subset of complete views. A zero
// lower count elsewhere imposes no requirement to match that bin.
pub open spec fn certified_mass<V>(bins:hd::Bins<V>, l:nat, r:nat,
    lower_l:d::LowerCounts<V>, lower_r:d::LowerCounts<V>) -> nat {
    law::sum(bins,|b:d::Bin<V>| prefix_distance::meet(lower_l(b.view)*r,lower_r(b.view)*l))
}

proof fn lower_overlap<V>(bins:hd::Bins<V>, l:nat, r:nat,
    lower_l:d::LowerCounts<V>, lower_r:d::LowerCounts<V>)
    requires d::certified_counts(bins,lower_l,lower_r),
    ensures certified_mass(bins,l,r,lower_l,lower_r) <= prefix_distance::matched(bins,l,r),
    decreases bins.len()
{
    if bins.len() > 0 {
        let p = bins.drop_last();
        assert forall|i:int| 0 <= i < p.len() implies #[trigger] p[i] == bins[i] by {};
        lower_overlap(p,l,r,lower_l,lower_r);
        let b = bins.last();
        assert(b == bins[bins.len()-1]);
        assert(lower_l(b.view)*r <= b.left*r) by(nonlinear_arith)
            requires lower_l(b.view) <= b.left;
        assert(lower_r(b.view)*l <= b.right*l) by(nonlinear_arith)
            requires lower_r(b.view) <= b.right;
    }
}

pub proof fn partial_certificate<V>(bins:hd::Bins<V>, lower_l:d::LowerCounts<V>, lower_r:d::LowerCounts<V>)
    requires hd::qualified(bins), d::certified_counts(bins,lower_l,lower_r),
    ensures ({
        let l = d::left_total(bins);
        let r = d::right_total(bins);
        let common = certified_mass(bins,l,r,lower_l,lower_r);
        &&& d::variation(bins) <= 1real - d::arm_rate(common,d::denominator(bins))
        &&& common > 0 ==> d::variation(bins) < 1real
    }),
{
    let l = d::left_total(bins);
    let r = d::right_total(bins);
    let n = d::denominator(bins);
    let c = certified_mass(bins,l,r,lower_l,lower_r);
    let m = prefix_distance::matched(bins,l,r);
    lower_overlap(bins,l,r,lower_l,lower_r);
    prefix_distance::overlap(bins);
    assert(n > 0) by(nonlinear_arith) requires n == l*r, l>0, r>0;
    assert(c as real / n as real <= m as real / n as real) by(nonlinear_arith)
        requires c<=m, n>0;
    if c>0 {
        assert(c as real / n as real > 0real) by(nonlinear_arith) requires c>0, n>0;
    }
}

// Enumerate the reader's finite coin tapes by index. Each index fixes the
// strategy (including adaptive stops) but leaves the system coins random.
// bins(i) holds the two conditional transcript laws under that strategy.
// The same coin distribution is used in both experiments.
pub type Conditional<V> = spec_fn(nat) -> hd::Bins<V>;
pub type CoinWeight = spec_fn(nat) -> real;
pub type InformedTest<V> = spec_fn(nat,V) -> bool;

pub open spec fn seed_gap<V>(n:nat, w:CoinWeight, bins:Conditional<V>, test:InformedTest<V>)
    -> real decreases n
{
    if n == 0 { 0real } else {
        let i = (n-1) as nat;
        seed_gap(i,w,bins,test) + w(i)*d::gap(bins(i),|v:V| test(i,v))
    }
}

pub open spec fn seed_distance<V>(n:nat, w:CoinWeight, bins:Conditional<V>) -> real decreases n {
    if n == 0 { 0real } else {
        let i = (n-1) as nat;
        seed_distance(i,w,bins) + w(i)*d::variation(bins(i))
    }
}

pub open spec fn seed_mass(n:nat, w:CoinWeight) -> real decreases n {
    if n == 0 { 0real } else { let i = (n-1) as nat; seed_mass(i,w) + w(i) }
}

// The reader sees its own coins, so the best final decision can choose
// the optimal transcript test for that exact coin. The weighted bound is
// attained even when the optimal decisions disagree across seeds.
pub proof fn randomized_reader<V>(n:nat, w:CoinWeight, bins:Conditional<V>, test:InformedTest<V>)
    requires forall|i:nat| i<n ==> #[trigger] w(i)>=0real && (w(i)>0real ==> hd::qualified(bins(i))),
    ensures ({
        let best = |i:nat,v:V| d::best(bins(i))(v);
        let tv = seed_distance(n,w,bins);
        &&& -tv <= seed_gap(n,w,bins,test) <= tv
        &&& seed_gap(n,w,bins,best) == tv
        &&& 0real <= tv <= seed_mass(n,w)
    }),
    decreases n
{
    if n > 0 {
        let i = (n-1) as nat;
        randomized_reader(i,w,bins,test);
        let weight = w(i);
        let tv = d::variation(bins(i));
        let test_i = |v:V| test(i,v);
        if weight > 0real {
            d::normalized_total_variation(bins(i));
            assert(-tv <= d::gap(bins(i),test_i) <= tv);
        }
        assert(-(weight*tv) <= weight*d::gap(bins(i),test_i) <= weight*tv) by(nonlinear_arith)
            requires weight==0real || (weight>0real && -tv<=d::gap(bins(i),test_i)<=tv);
        assert(0real <= weight*tv <= weight) by(nonlinear_arith)
            requires weight==0real || (weight>0real && 0real<=tv<=1real);
        let best = |k:nat,v:V| d::best(bins(k))(v);
        assert((|v:V| best(i,v)) =~= d::best(bins(i)));
        assert(weight*d::gap(bins(i),d::best(bins(i))) == weight*tv) by(nonlinear_arith)
            requires weight==0real || d::gap(bins(i),d::best(bins(i)))==tv;
        assert(seed_gap(n,w,bins,best) == seed_distance(n,w,bins));
        assert(-seed_distance(n,w,bins) <= seed_gap(n,w,bins,test) <= seed_distance(n,w,bins));
    }
}

pub proof fn deterministic_bound<V>(n:nat, w:CoinWeight, bins:Conditional<V>, limit:real)
    requires forall|i:nat| i<n ==> #[trigger] w(i)>=0real
              && (w(i)>0real ==> d::variation(bins(i)) <= limit),
    ensures seed_distance(n,w,bins) <= seed_mass(n,w)*limit,
    decreases n
{
    if n>0 {
        let i = (n-1) as nat;
        deterministic_bound(i,w,bins,limit);
        assert(w(i)*d::variation(bins(i)) <= w(i)*limit) by(nonlinear_arith)
            requires w(i)==0real || (w(i)>0real && d::variation(bins(i))<=limit);
        assert((seed_mass(i,w)+w(i))*limit == seed_mass(i,w)*limit+w(i)*limit) by(nonlinear_arith);
    }
}

// A violation by a normalized randomized strategy yields an actual
// positive-weight deterministic coin fixing that violates the same bound.
pub proof fn violating_seed<V>(n:nat, w:CoinWeight, bins:Conditional<V>, test:InformedTest<V>,
                               limit:real) -> (i:nat)
    requires seed_mass(n,w)==1real,
        forall|j:nat| j<n ==> #[trigger] w(j)>=0real && (w(j)>0real ==> hd::qualified(bins(j))),
        seed_gap(n,w,bins,test)>limit || -seed_gap(n,w,bins,test)>limit,
    ensures i<n, w(i)>0real, d::variation(bins(i))>limit,
{
    randomized_reader(n,w,bins,test);
    if !(exists|j:nat| j<n && #[trigger] w(j)>0real && d::variation(bins(j))>limit) {
        deterministic_bound(n,w,bins,limit);
    }
    choose|j:nat| j<n && #[trigger] w(j)>0real && d::variation(bins(j))>limit
}

// In both worlds a fair observer coin and a fair metadata bit have the
// same separate marginals. Their correlation alone can disclose the arm.
pub proof fn known_coin(raw_test:d::Test<p::History<bool>>)
    -> (w:(hd::Runs<bool,()>,hd::Output<bool,(),View<bool,bool>>,
           hd::Output<bool,(),View<bool,bool>>,d::Test<View<bool,bool>>))
    ensures ({
        let (runs,x,y,test) = w;
        let bytes_only = |v:View<bool,bool>| raw_test(v.1);
        &&& hd::total(runs) == 2
        &&& hd::accepted(runs,x,bytes_only) == hd::accepted(runs,y,bytes_only)
        &&& hd::accepted(runs,x,test) == 2 && hd::accepted(runs,y,test) == 0
    })
{
    let make = |flip:bool| -> Setup<bool,(),bool,bool> {
        |run:(bool,Seq<()>)| {
            let driver:p::Driver<bool> = |_:p::History<bool>| p::Step {
                metadata:run.0 != flip, result:p::Return::Pending,
                pipe:p::Snapshot { owner:Seq::empty(), appended:false, closed:false }
            };
            (run.0,Seq::<u8>::empty(),driver)
        }
    };
    let strat:Strategy<bool,bool> = |_:bool| { |_:p::History<bool>| Some(p::Probe::Count) };
    let x = observe(make(false),strat,1);
    let y = observe(make(true),strat,1);
    let z = (false,Seq::<()>::empty());
    let o = (true,Seq::<()>::empty());
    let runs:hd::Runs<bool,()> = seq![(z,1nat),(o,1nat)];
    assert(runs.drop_last() =~= seq![(z,1nat)]);
    assert(runs.drop_last().drop_last() =~= Seq::empty());
    let test = |v:View<bool,bool>| v.1.len() == 1 && v.0 == v.1[0].0;
    reveal_with_fuel(crate::adaptive_law::sum,3);
    reveal_with_fuel(p::transcript,2);
    assert(x(z).1 =~= y(o).1 && x(o).1 =~= y(z).1);
    assert(test(x(z)) && test(x(o)) && !test(y(z)) && !test(y(o)));
    (runs,x,y,test)
}

}
