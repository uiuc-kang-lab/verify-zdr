//! Compose the reviewed release and an independently qualified installed simulator.
use vstd::prelude::*;

verus! {

pub struct Tape {
    pub weight: nat,
    pub real: real,
    pub reviewed_ideal: real,
    pub alternate: real,
    pub simulator: real,
    pub credit: Option<(real,real,real)>,
}

pub open spec fn within(a:real, b:real, cap:real) -> bool { a <= b+cap && b <= a+cap }

pub open spec fn qualified(t:Tape) -> bool {
    &&& 0real <= t.real <= 1real && 0real <= t.simulator <= 1real
    &&& match t.credit {
        Some((release,transfer,response)) =>
            within(t.real,t.reviewed_ideal,release) && within(t.reviewed_ideal,t.alternate,transfer)
            && within(t.alternate,t.simulator,response),
        None => true,
    }
}

pub open spec fn price(t:Tape) -> real {
    match t.credit {
        None => 1real,
        Some((a,b,c)) => if a+b+c < 1real { a+b+c } else { 1real },
    }
}

pub proof fn one(t:Tape)
    requires qualified(t),
    ensures within(t.real,t.simulator,price(t)),
{
    match t.credit { None => {}, Some((a,b,c)) => {} }
}

pub open spec fn weighted(ts:Seq<Tape>, score:spec_fn(Tape)->real) -> real decreases ts.len() {
    if ts.len()==0 { 0real } else { weighted(ts.drop_last(),score) + (ts.last().weight as real)*score(ts.last()) }
}

pub proof fn mixture(ts:Seq<Tape>)
    requires forall|i:int| 0 <= i < ts.len() && (#[trigger] ts[i]).weight > 0 ==> qualified(ts[i]),
    ensures ({
        let a = weighted(ts,|t:Tape| t.real);
        let b = weighted(ts,|t:Tape| t.simulator);
        within(a,b,weighted(ts,|t:Tape| price(t)))
    }),
    decreases ts.len(),
{
    if ts.len()>0 {
        let prior=ts.drop_last();
        assert forall|i:int| 0<=i<prior.len() && (#[trigger] prior[i]).weight>0 implies qualified(prior[i]) by {
            assert(prior[i]==ts[i]);
        }
        mixture(prior);
        let t=ts.last();
        assert(t==ts[ts.len()-1]);
        if t.weight>0 { one(t); }
        let w=t.weight as real;
        let a=t.real; let b=t.simulator; let c=price(t);
        assert(w*a <= w*b+w*c && w*b <= w*a+w*c) by(nonlinear_arith)
            requires 0real <= w, w==0real || (a<=b+c && b<=a+c);
    }
}

} // verus!
