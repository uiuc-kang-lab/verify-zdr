use vstd::prelude::*;

verus! {
// Uniform operation-cost intervals can use any common unit. Both the
// operation's actual cost and the endpoints may be nonintegral.
pub struct Range { pub low: real, pub high: real }
pub open spec fn inside(r: Range, x: real) -> bool { 0real <= r.low <= x <= r.high }
pub open spec fn larger(x: real, y: real) -> real { if x >= y { x } else { y } }

pub proof fn sum_range(a: Range, b: Range, x: real, y: real)
    requires inside(a, x), inside(b, y),
    ensures inside(Range { low: a.low+b.low, high: a.high+b.high }, x+y),
{}

pub proof fn repeat_range(n: nat, a: Range, x: real)
    requires inside(a,x),
    ensures inside(Range { low: (n as real)*a.low, high: (n as real)*a.high }, (n as real)*x),
{
    assert(0real <= (n as real)*a.low <= (n as real)*x <= (n as real)*a.high)
        by(nonlinear_arith) requires 0real <= (n as real), 0real <= a.low <= x <= a.high;
}

pub proof fn max_range(a: Range, b: Range, x: real, y: real)
    requires inside(a, x), inside(b, y),
    ensures inside(Range { low: larger(a.low,b.low), high: larger(a.high,b.high) }, larger(x,y)),
{}

pub open spec fn upper(cap: int, r: Range) -> real {
    if cap >= 0 { (cap as real)*r.high } else { (cap as real)*r.low }
}

pub proof fn price(coefficient: int, cap: int, actual: real, r: Range)
    requires coefficient <= cap, inside(r, actual),
    ensures (coefficient as real)*actual <= upper(cap,r),
{
    assert((coefficient as real)*actual <= (cap as real)*actual) by(nonlinear_arith)
        requires (coefficient as real) <= (cap as real), actual >= 0real;
    if cap >= 0 {
        assert((cap as real)*actual <= (cap as real)*r.high) by(nonlinear_arith)
            requires 0real <= (cap as real), actual <= r.high;
    } else {
        assert((cap as real)*actual <= (cap as real)*r.low) by(nonlinear_arith)
            requires (cap as real) < 0real, r.low <= actual;
    }
}

pub struct Charge {
    pub actual_count: int, pub cap: int, pub actual_cost: real, pub range: Range,
}
pub open spec fn actual(charges: Seq<Charge>) -> real decreases charges.len() {
    if charges.len()==0 { 0real } else {
        let c=charges.last();
        actual(charges.drop_last())+(c.actual_count as real)*c.actual_cost
    }
}
pub open spec fn allowance(charges: Seq<Charge>) -> real decreases charges.len() {
    if charges.len()==0 { 0real } else {
        let c=charges.last();
        allowance(charges.drop_last())+upper(c.cap,c.range)
    }
}

pub proof fn runtime(charges: Seq<Charge>)
    requires forall|i:int| 0<=i<charges.len() ==> {
        let c=#[trigger] charges[i]; c.actual_count<=c.cap && inside(c.range,c.actual_cost)
    },
    ensures actual(charges)<=allowance(charges), actual(charges)<=larger(0real,allowance(charges)),
    decreases charges.len(),
{
    if charges.len()>0 {
        let c=charges.last();
        assert(c==charges[charges.len()-1]);
        price(c.actual_count,c.cap,c.actual_cost,c.range);
        let rest=charges.drop_last();
        assert forall|i:int| 0<=i<rest.len() implies {
            let t=#[trigger] rest[i]; t.actual_count<=t.cap && inside(t.range,t.actual_cost)
        } by { assert(rest[i]==charges[i]); }
        runtime(rest);
    }
}
}
