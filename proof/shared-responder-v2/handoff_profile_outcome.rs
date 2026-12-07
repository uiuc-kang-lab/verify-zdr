//! Exact cost of using one already fixed public decision at the addressed header deadline.
use crate::{header_deadline as deadline, response_header_calibration as cut};
use crate::header_law::{Law, expectation};
use committed_application::{Checkpoint, response_cut_observer::Cut};
use confined_boundary::client;
use owned_application::{Checkpoint as RealCheckpoint, causal_sizing::Decision};
use vstd::prelude::*;

verus! {

pub open spec fn unreturned_match<H:RealCheckpoint,K:Checkpoint>(
    row:cut::Row<H>, result:Cut<K>, decision:Decision, cap:u32,
) -> nat {
    if deadline::matches(row.1,cut::offer_for(decision.body(),cap)) && result.bytes.len()==0 {1nat} else {0nat}
}

// A missing writer and a wrong length can occur together. Only a correct size with
// an empty return is an additional cost beyond the calibrated prediction misses.
pub proof fn exact<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(
    rows:Law<cut::Row<H>>, socket:usize, cap:u32, decision:Decision, at:spec_fn(cut::Row<H>)->Cut<K>,
)
    requires cut::attributed::<C,H>(rows,socket,cap),
        forall|i:int| 0<=i<rows.len() ==> ({
            let row=(#[trigger] rows[i]).0;
            cut::accounted::<C,K>(at(row),decision,socket,cap,row.0.count.unwrap())
        }),
    ensures expectation(rows,|s:cut::Row<H>|cut::term(s,at(s))) ==
        deadline::miss(cut::attempts(rows),cut::offer_for(decision.body(),cap)) +
        expectation(rows,|s:cut::Row<H>|unreturned_match(s,at(s),decision,cap)),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prior=rows.drop_last();
        let (s,w)=rows.last();
        assert forall|i:int| 0<=i<prior.len() implies (#[trigger] prior[i])==rows[i] by {};
        exact::<C,H,K>(prior,socket,cap,decision,at);
        cut::compare::<C,H,K>(s.0,s.1,at(s),decision,socket,cap);
        let attempts=cut::attempts(rows);
        let offer=cut::offer_for(decision.body(),cap);
        assert(attempts==cut::attempts(prior).push((s.1,w)));
        assert(attempts.drop_last()==cut::attempts(prior));
        assert(attempts.last()==(s.1,w));
        let misses=|a:deadline::Attempt| if deadline::matches(a,offer) {0nat}else{1nat};
        let r=at(s);
        if deadline::matches(s.1,cut::offer_for(decision.body(),cap)) {
            if r.bytes.len()==0 {
                s.0.header_bytes::<C>();
                assert(s.0.bytes.len()>0);
            } else {
                assert(cut::installed(r,decision));
            }
        }
        let mismatch=cut::term(s,r);
        let extra=unreturned_match(s,r,decision,cap);
        assert(mismatch==misses(s.1)+extra);
        assert(w*mismatch==w*misses(s.1)+w*extra) by(nonlinear_arith)
            requires mismatch==misses(s.1)+extra;
        assert(deadline::miss(attempts,offer)==deadline::miss(cut::attempts(prior),offer)+w*misses(s.1));
        assert(expectation(rows,|v:cut::Row<H>|cut::term(v,at(v))) ==
            expectation(prior,|v:cut::Row<H>|cut::term(v,at(v)))+w*mismatch);
        assert(expectation(rows,|v:cut::Row<H>|unreturned_match(v,at(v),decision,cap)) ==
            expectation(prior,|v:cut::Row<H>|unreturned_match(v,at(v),decision,cap))+w*extra);
    } else {
        assert(cut::attempts(rows).len()==0);
    }
}
}
