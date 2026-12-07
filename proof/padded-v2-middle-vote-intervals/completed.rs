//! Signed bounds on the completed endpoints for each original host tape.
use crate::{bridge, intervals::Directed};
use vstd::prelude::*;

verus! {

pub open spec fn lower(a:real,b:real) -> real { if a<b { a } else { b } }
pub open spec fn upper(a:real,b:real) -> real { if a>b { a } else { b } }
pub open spec fn contains(v:Directed, p:real) -> bool { v.lower<=p<=v.upper }
pub open spec fn expand(v:Directed, fee:real) -> Directed {
    Directed {lower:upper(0real,v.lower-fee),upper:lower(1real,v.upper+fee)}
}

pub open spec fn completed(ideal:Directed, alt:Directed, middle:Directed, release:real, response:real) -> Directed {
    let r=expand(ideal,release);
    let s=expand(alt,response);
    Directed {lower:upper(r.lower-s.upper,middle.lower-release-response),
              upper:lower(r.upper-s.lower,middle.upper+release+response)}
}

pub proof fn enclose(r:real,i:real,a:real,s:real,ideal:Directed,alt:Directed,middle:Directed,
    release:real,response:real)
    requires 0real<=r<=1real, 0real<=s<=1real, contains(ideal,i), contains(alt,a), contains(middle,i-a),
        bridge::within(r,i,release), bridge::within(a,s,response),
    ensures contains(completed(ideal,alt,middle,release,response),r-s),
{}

pub struct Tape {
    pub weight:nat, pub real:real, pub simulator:real, pub difference:Directed,
}

pub open spec fn sum(ts:Seq<Tape>, f:spec_fn(Tape)->real) -> real decreases ts.len() {
    if ts.len()==0 {0real} else {sum(ts.drop_last(),f)+(ts.last().weight as real)*f(ts.last())}
}

pub proof fn signed_sum(ts:Seq<Tape>)
    requires forall|k:int| 0<=k<ts.len() && (#[trigger] ts[k]).weight>0
        ==> contains(ts[k].difference,ts[k].real-ts[k].simulator),
    ensures ({
        let d=sum(ts,|t:Tape| t.real)-sum(ts,|t:Tape| t.simulator);
        sum(ts,|t:Tape| t.difference.lower)<=d<=sum(ts,|t:Tape| t.difference.upper)
    }),
    decreases ts.len(),
{
    if ts.len()>0 {
        let before=ts.drop_last();
        assert forall|k:int| 0<=k<before.len() && (#[trigger] before[k]).weight>0
            implies contains(before[k].difference,before[k].real-before[k].simulator) by {
            assert(before[k]==ts[k]);
        }
        signed_sum(before);
        let t=ts.last();
        assert(t==ts[ts.len()-1]);
        let w=t.weight as real;
        let a=t.real; let b=t.simulator; let l=t.difference.lower; let h=t.difference.upper;
        assert(w*l<=w*a-w*b<=w*h) by(nonlinear_arith)
            requires 0real<=w, w==0real || l<=a-b<=h;
    }
}

} // verus!
