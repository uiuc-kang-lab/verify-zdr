// Finite measured failure of a correspondence, with no secrecy guessing experiment.
pub mod auth_tickets {
use vstd::prelude::*;
use crate::packet_math::{self as math, Assignment,Term};
verus! {

pub proof fn failure_mass(terms:Seq<Term>,actual:Assignment,cap:Assignment,bad:nat,w:nat)
    requires w>0,bad<=w,actual.covered_by(cap),
        math::wf(terms,actual.counts.len(),actual.nums.len()),
        bad*actual.den <= w*actual.numerator(terms),
    ensures ({
        let n=cap.numerator(terms);
        let tickets=math::epsilon(w,n,cap.den);
        &&& bad<=tickets<=w
        &&& tickets*cap.den<=w*n
        &&& tickets<w ==> (tickets+1)*cap.den>w*n
    }),
{
    math::polynomial_bound(terms,actual,cap);
    let n=cap.numerator(terms);let f=actual.numerator(terms);
    let a=actual.den;let d=cap.den;
    assert(bad*d<=w*n) by(nonlinear_arith)
        requires bad*a<=w*f,f*d<=n*a,a>0,d>0,bad>=0,w>=0;
    math::quantized(w,n,d);
    let tickets=math::epsilon(w,n,d);
    if bad>tickets {
        assert((tickets+1)*d<=bad*d) by(nonlinear_arith) requires bad>=tickets+1,d>0;
    }
}

// Both predicates live on one law. Aggregate each original row, including
// repeated traces, and count simultaneous failures only once.
pub open spec fn mass<X>(law:confined_boundary::finite_oracle::Law<X>,test:spec_fn(X)->bool)->nat {
    confined_boundary::finite_oracle::expectation(law,|x:X|if test(x) {1nat}else{0nat})
}
pub proof fn union_counts<X>(law:confined_boundary::finite_oracle::Law<X>,i:spec_fn(X)->bool,r:spec_fn(X)->bool)
    ensures ({
        let either=mass(law,|x:X|i(x)||r(x));let both=mass(law,|x:X|i(x)&&r(x));
        &&& either+both==mass(law,i)+mass(law,r)
        &&& either<=confined_boundary::finite_oracle::weight(law)
    }), decreases law.len(),
{
    if law.len()>0 {
        union_counts(law.drop_last(),i,r);
        let x=law.last().0;
        if i(x) {if r(x) {}else{}} else {if r(x) {}else{}}
    }
}
pub proof fn either<X>(law:confined_boundary::finite_oracle::Law<X>,i:spec_fn(X)->bool,r:spec_fn(X)->bool,cap_i:nat,cap_r:nat)
    requires mass(law,i)<=cap_i,mass(law,r)<=cap_r,
    ensures mass(law,|x:X|i(x)||r(x))<=confined_boundary::finite_oracle::weight(law),
        mass(law,|x:X|i(x)||r(x))+mass(law,|x:X|i(x)&&r(x))<=cap_i+cap_r,
{union_counts(law,i,r);}

} // verus!
}
