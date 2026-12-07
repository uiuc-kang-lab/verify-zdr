// Price successive invocations on one run, allowing each its own selector and unit costs.
pub mod observer_budget {
use super::*;
use stopped_public_observer::{Cut, Selection, Transfer};
verus! {
pub struct Invocation {
    pub selector: Selection,
    pub cut: Cut<Transfer>,
    pub work: stop_cost::Work,
    pub unit_cost: Seq<real>,
}

pub open spec fn admitted(x: Invocation, probe: bool, prices: Seq<real>) -> bool {
    &&& incremental_stop::exact(x.selector, x.cut, x.work)
    &&& x.selector.first.is_some() ==> probe
    &&& x.unit_cost.len() == 7
    &&& forall|i:int| 0 <= i < 7 ==> 0real <= #[trigger] x.unit_cost[i] <= prices[i]
}

pub open spec fn tokens(xs: Seq<Invocation>) -> nat decreases xs.len() {
    if xs.len() == 0 { 0 } else { tokens(xs.drop_last()) + xs.last().cut.seen.len() }
}

pub open spec fn count(xs: Seq<Invocation>, i: int) -> nat decreases xs.len() {
    if xs.len() == 0 { 0 } else { count(xs.drop_last(), i) + stop_cost::counts(xs.last().work)[i] }
}

pub open spec fn spent(xs: Seq<Invocation>, i: int) -> real decreases xs.len() {
    if xs.len() == 0 { 0real } else {
        spent(xs.drop_last(), i) + (stop_cost::counts(xs.last().work)[i] as real) * xs.last().unit_cost[i]
    }
}

// Compile, predicate, view, visit, payload read, arrival, vote.
pub open spec fn caps(calls: nat, n: nat, probe: bool) -> Seq<nat> {
    seq![calls, calls+n, 0nat, n, if probe { n } else { 0nat }, n, calls]
}

proof fn class_bound(xs: Seq<Invocation>, i: int, probe: bool, prices: Seq<real>)
    requires 0 <= i < 7, prices.len() == 7, 0real <= prices[i],
        forall|j:int| 0 <= j < xs.len() ==> admitted(#[trigger] xs[j], probe, prices),
    ensures count(xs,i) <= caps(xs.len(), tokens(xs), probe)[i],
        spent(xs,i) <= (count(xs,i) as real) * prices[i],
    decreases xs.len(),
{
    if xs.len() > 0 {
        let rest = xs.drop_last();
        let x = xs.last();
        assert(x == xs[xs.len()-1]);
        assert forall|j:int| 0 <= j < rest.len() implies admitted(#[trigger] rest[j], probe, prices)
            by { assert(rest[j] == xs[j]); }
        class_bound(rest, i, probe, prices);
        incremental_stop::bounded(x.selector, x.cut, x.work, x.cut.seen.len(), probe);
        let row = stop_cost::counts(x.work)[i];
        assert(row <= incremental_stop::caps(probe, x.cut.seen.len())[i]);
        assert(caps(rest.len(), tokens(rest), probe)[i] + incremental_stop::caps(probe, x.cut.seen.len())[i]
               == caps(xs.len(), tokens(xs), probe)[i]) by {
            if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {} else if i==4 {} else if i==5 {} else {}
        }
        pricing::price(row as int, row as int, x.unit_cost[i], pricing::Range { low: 0real, high: prices[i] });
        assert(((count(rest,i) + row) as real) * prices[i]
            == (count(rest,i) as real)*prices[i] + (row as real)*prices[i]) by (nonlinear_arith);
    }
}

pub open spec fn total(xs: Seq<Invocation>, k: nat) -> real decreases k {
    if k==0 { 0real } else { total(xs,(k-1) as nat) + spent(xs,k-1) }
}

pub open spec fn allowance(c: Seq<nat>, prices: Seq<real>, k: nat) -> real decreases k {
    if k==0 { 0real } else { allowance(c,prices,(k-1) as nat) + (c[k-1] as real)*prices[k-1] }
}

proof fn sum_classes(xs: Seq<Invocation>, calls: nat, n: nat, probe: bool, prices: Seq<real>, k: nat)
    requires k<=7, xs.len()<=calls, tokens(xs)<=n, prices.len()==7,
        forall|i:int| 0<=i<7 ==> 0real <= #[trigger] prices[i],
        forall|j:int| 0<=j<xs.len() ==> admitted(#[trigger] xs[j], probe, prices),
    ensures total(xs,k) <= allowance(caps(calls,n,probe),prices,k),
    decreases k,
{
    if k>0 {
        let i=k-1;
        sum_classes(xs,calls,n,probe,prices,i as nat);
        class_bound(xs,i,probe,prices);
        assert(caps(xs.len(),tokens(xs),probe)[i] <= caps(calls,n,probe)[i]) by {
            if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {} else if i==4 {} else if i==5 {} else {}
        }
        let c = caps(calls,n,probe)[i];
        pricing::price(count(xs,i) as int, c as int, prices[i], pricing::Range { low: prices[i], high: prices[i] });
    }
}

pub proof fn runtime(xs: Seq<Invocation>, calls: nat, n: nat, probe: bool, prices: Seq<real>,
                     remaining: real, other_upper: real, cutoff: real)
    requires xs.len()<=calls, tokens(xs)<=n, prices.len()==7,
        forall|i:int| 0<=i<7 ==> 0real <= #[trigger] prices[i],
        forall|j:int| 0<=j<xs.len() ==> admitted(#[trigger] xs[j], probe, prices),
        0real<=remaining<=other_upper, other_upper + allowance(caps(calls,n,probe),prices,7)<=cutoff,
    ensures remaining + total(xs,7) <= cutoff,
{
    sum_classes(xs,calls,n,probe,prices,7);
}
}
}
