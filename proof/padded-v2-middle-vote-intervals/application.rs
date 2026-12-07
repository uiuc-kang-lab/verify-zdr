//! Link separately weighted original ballot rosters to signed host mixtures.
use crate::{bridge, completed, intervals::{self, Directed, Row as Vote}};
use vstd::prelude::*;

verus! {

pub open spec fn arm(rows:Seq<Vote>) -> Directed {
    Directed { lower:intervals::low(rows), upper:intervals::high(rows) }
}

pub open spec fn per_tape(reference:Seq<Vote>, alternate:Seq<Vote>, release:real,response:real) -> Directed {
    completed::completed(arm(reference),arm(alternate),intervals::middle(reference,alternate),release,response)
}

pub proof fn completed_rosters(
    reference:Seq<Vote>, alternate:Seq<Vote>, left_votes:Seq<bool>, right_votes:Seq<bool>,
    real_rate:real, installed:real, release:real, response:real,
)
    requires
        intervals::compatible(reference,left_votes), intervals::compatible(alternate,right_votes),
        intervals::mass(reference).total > 0, intervals::mass(alternate).total > 0,
        0real <= real_rate <= 1real, 0real <= installed <= 1real,
        bridge::within(real_rate,intervals::rate(reference,left_votes),release),
        bridge::within(intervals::rate(alternate,right_votes),installed,response),
    ensures completed::contains(per_tape(reference,alternate,release,response),real_rate-installed),
{
    intervals::rate_bounds(reference,left_votes);
    intervals::rate_bounds(alternate,right_votes);
    intervals::directed(reference,alternate,left_votes,right_votes);
    completed::enclose(real_rate,intervals::rate(reference,left_votes),intervals::rate(alternate,right_votes),
        installed,arm(reference),arm(alternate),intervals::middle(reference,alternate),release,response);
}

pub enum Evidence {
    Direction(Directed),
    Scalar(real),
    Unsupported,
}

pub struct Tape {
    pub weight:nat,
    pub real:real,
    pub simulator:real,
    pub evidence:Evidence,
}

pub open spec fn endpoints(evidence:Evidence) -> Directed {
    match evidence {
        Evidence::Direction(bounds) => bounds,
        Evidence::Scalar(cap) => {
            let clipped = completed::lower(1real,cap);
            Directed { lower:-clipped, upper:clipped }
        },
        Evidence::Unsupported => Directed { lower:-1real, upper:1real },
    }
}

pub open spec fn qualified(t:Tape) -> bool {
    &&& 0real <= t.real <= 1real && 0real <= t.simulator <= 1real
    &&& match t.evidence {
        Evidence::Direction(bounds) => completed::contains(bounds,t.real-t.simulator),
        Evidence::Scalar(cap) => bridge::within(t.real,t.simulator,cap),
        Evidence::Unsupported => true,
    }
}

pub proof fn fallbacks(t:Tape)
    requires qualified(t),
    ensures completed::contains(endpoints(t.evidence),t.real-t.simulator),
{
    match t.evidence {
        Evidence::Direction(bounds) => {},
        Evidence::Scalar(cap) => {},
        Evidence::Unsupported => {},
    }
}

pub open spec fn original(ts:Seq<Tape>) -> Seq<completed::Tape> {
    ts.map(|_:int,t:Tape| completed::Tape {
        weight:t.weight, real:t.real, simulator:t.simulator, difference:endpoints(t.evidence),
    })
}

pub open spec fn total(ts:Seq<completed::Tape>) -> real {
    completed::sum(ts,|_:completed::Tape| 1real)
}

pub open spec fn average(ts:Seq<completed::Tape>, score:spec_fn(completed::Tape)->real) -> real {
    completed::sum(ts,score)/total(ts)
}

proof fn normalize(l:real,h:real,r:real,s:real,d:real)
    requires l <= r-s <= h, d > 0real,
    ensures l/d <= r/d-s/d <= h/d,
{
    let a=l/d; let b=r/d; let c=s/d; let e=h/d;
    assert(a*d==l && b*d==r && c*d==s && e*d==h) by(nonlinear_arith)
        requires d>0real, a==l/d, b==r/d, c==s/d, e==h/d;
    assert(a<=b-c<=e) by(nonlinear_arith)
        requires d>0real, a*d==l, b*d==r, c*d==s, e*d==h, l<=r-s<=h;
}

pub proof fn original_mixture(tapes:Seq<Tape>)
    requires total(original(tapes)) > 0real,
        forall|i:int| 0<=i<tapes.len() && (#[trigger] tapes[i]).weight>0 ==> qualified(tapes[i]),
    ensures ({
        let ts=original(tapes);
        let actual=average(ts,|t:completed::Tape| t.real)-average(ts,|t:completed::Tape| t.simulator);
        average(ts,|t:completed::Tape| t.difference.lower)<=actual<=average(ts,|t:completed::Tape| t.difference.upper)
    }),
{
    let ts=original(tapes);
    assert forall|i:int| 0<=i<ts.len() && (#[trigger] ts[i]).weight>0
        implies completed::contains(ts[i].difference,ts[i].real-ts[i].simulator) by {
            let t=tapes[i];
            assert(ts[i].weight==t.weight && ts[i].real==t.real && ts[i].simulator==t.simulator);
            assert(ts[i].difference==endpoints(t.evidence));
            fallbacks(t);
        }
    completed::signed_sum(ts);
    normalize(
        completed::sum(ts,|t:completed::Tape| t.difference.lower),
        completed::sum(ts,|t:completed::Tape| t.difference.upper),
        completed::sum(ts,|t:completed::Tape| t.real),
        completed::sum(ts,|t:completed::Tape| t.simulator),
        total(ts),
    );
}

} // verus!
