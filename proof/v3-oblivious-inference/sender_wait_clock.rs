//! Linux pselect6 timeout copyback on an enrolled sender wait.
//! Verify with "verus --crate-type=lib sender_wait_clock.rs".
use vstd::prelude::*;

verus! {

// For a normalized positive interval on the ordinary writable, non-sticky
// path, fs/select.c takes two host monotonic samples and writes the remaining
// timespec at poll_select_finish. If the budget has expired the value is zero.
// A zero input bypasses the copy and also leaves a zero timespec. The caller
// must account separately for faults, STICKY_TIMEOUTS and any visible kernel
// effects. q <= 250s in the profile; we require non-overflow of the endpoint
// in timespec64_add_safe. The profile's clocks are far below TIME64_MAX.
pub open spec fn floor_zero(n:int) -> int { if n < 0 {0} else {n} }
pub open spec fn left(q:int, start:int, finish:int) -> int {
    floor_zero(q - (finish-start))
}
pub open spec fn ordinary_range(q:int, host_start:int) -> bool {
    0 <= q <= 250000000000 && 0 <= host_start &&
        host_start + q < 9223372036854775807int * 1000000000
}
pub proof fn kernel_clock(q:int, start:int, finish:int, offset:int)
    requires ordinary_range(q,start), start <= finish,
    ensures left(q,start,finish) == floor_zero(start+q-finish),
        0 <= left(q,start,finish) <= q,
        (left(q,start,finish) == 0) == (finish-start >= q),
        (left(q,start,finish) > 0) ==> finish-start == q-left(q,start,finish),
        left(q,start,finish) == left(q,start+offset,finish+offset),
{}

// Intervals must refer to the same monotonic time coordinate after any
// constant time-namespace translation. Gated userspace stamps may both
// include that offset while kernel samples omit it. Mixing coordinates with
// different unknown offsets does not establish the bracket.
pub struct Bracket { pub lo:int, pub hi:int }
pub open spec fn valid(b:Bracket) -> bool { b.lo <= b.hi }
pub open spec fn contains(b:Bracket, t:int) -> bool { b.lo <= t <= b.hi }
pub open spec fn duration(start:Bracket, finish:Bracket) -> Bracket {
    Bracket { lo:floor_zero(finish.lo-start.hi), hi:finish.hi-start.lo }
}
pub open spec fn possible_left(q:int, start:Bracket, finish:Bracket) -> Bracket {
    let d=duration(start,finish);
    Bracket { lo:floor_zero(q-d.hi), hi:floor_zero(q-d.lo) }
}

pub proof fn sharp_copyback(q:int, start:Bracket, finish:Bracket, r:int)
    requires q>=0, valid(start), valid(finish), start.lo<=finish.hi,
    ensures contains(possible_left(q,start,finish),r) == (
        exists|s:int,f:int| contains(start,s) && contains(finish,f) && s<=f &&
            #[trigger] left(q,s,f)==r),
{
    let b=duration(start,finish);
    if contains(possible_left(q,start,finish),r) {
        // For zero remaining, any feasible duration at least q suffices.
        let d=if r>0 {q-r} else if b.lo>q {b.lo} else {q};
        let s=if start.lo>finish.lo-d {start.lo} else {finish.lo-d};
        let f=s+d;
        assert(contains(start,s) && contains(finish,f) && s<=f && left(q,s,f)==r);
    }
}

// These are sharp *arithmetic* support bounds. The platform need not realize
// every integer on its clock, and no probabilities follow from an interval.
// Even exact syscall entry/return stamps just enclose the internal samples.
// Only a singleton interval fixes the reply without another timing law.
pub proof fn identified(q:int, start:Bracket, finish:Bracket)
    requires q>=0, valid(start), valid(finish), start.lo<=finish.hi,
    ensures ({
        let v=possible_left(q,start,finish);
        let d=duration(start,finish);
        &&& 0<=v.lo<=v.hi<=q
        &&& (v.lo==v.hi) == (d.lo>=q || d.lo==d.hi)
    }),
{}

// At a reached matching return, deciding equality requires the unsaturated
// remaining durations. Matching both saturated returns needs no further
// information about how long either arm overran its own endpoint.
pub proof fn same_copyback(lq:int, ls:int, lf:int, rq:int, rs:int, rf:int)
    requires lq>=0, rq>=0, ls<=lf, rs<=rf,
    ensures (left(lq,ls,lf)==left(rq,rs,rf)) ==
        ((lf-ls>=lq && rf-rs>=rq) || (lq-(lf-ls)==rq-(rf-rs) && lf-ls<lq)),
{}

// The Python caller uses its original absolute deadline after EINTR. At the
// deadline it requests a zero-time probe. A later sample ends the wait.
pub open spec fn retry(deadline:int, sample:int) -> Option<int> {
    if sample>deadline {None} else {Some(deadline-sample)}
}

// Distinguish the caller's next request from any visible timespec copied
// back on the interrupted syscall. The first clock sample used for q is a
// userspace sample; kernel setup can occur later. The retry samples after
// syscall return and signal handling. Both differences contribute exactly.
pub proof fn interrupted_request(deadline:int, issued:int, setup:int, finish:int, sampled:int)
    requires issued<=deadline, issued<=setup<=finish<=sampled,
    ensures ({
        let kernel_left=left(deadline-issued,setup,finish);
        match retry(deadline,sampled) {
            Some(q) => {
                &&& kernel_left-q == (setup-issued)+(sampled-finish)
                &&& 0<=q<=kernel_left<=deadline-issued
            },
            None => sampled>deadline,
        }
    }),
{}

// This holds for the final ordinary completed syscall after any number of
// interruptions, since all retries share the original userspace deadline.
// All event points here use one translated clock. The bound must not use a
// later caller sample to make a simulator decision at an earlier stop.
pub proof fn completed_wait(budget:int, gate:int, first:int, issued:int, setup:int,
                            finish:int, observed_after:int)
    requires budget>=0, gate<=first<=issued<=setup<=finish<=observed_after,
        issued<=first+budget,
    ensures ({
        let q=first+budget-issued;
        let r=left(q,setup,finish);
        &&& floor_zero(budget-(observed_after-gate))<=r<=q<=budget
        &&& r>0 ==> (observed_after-gate)-(budget-r)
                          == (first-gate)+(setup-issued)+(observed_after-finish)
        &&& r>0 ==> (setup-issued) <= (observed_after-gate)-(budget-r)
    }),
{}

// A positive returned duration localizes both kernel samples inside a common
// enclosing bracket. Every possible setup in the refined bracket yields a
// feasible completion by adding the one recovered elapsed duration.
pub proof fn invert_positive(q:int, outer:Bracket, r:int, s:int)
    requires q>=0, valid(outer), 0<r<=q,
    ensures (outer.lo<=s<=outer.hi-(q-r)) ==
        (exists|f:int| contains(outer,s) && contains(outer,f) && s<=f && #[trigger] left(q,s,f)==r),
{
    if outer.lo<=s<=outer.hi-(q-r) {
        let f=s+(q-r);
        assert(contains(outer,f) && s<=f && left(q,s,f)==r);
    }
}

// Existence of two ordinary clock paths with identical outer endpoints and
// success can distinguish returns in that view. Readiness itself supplies no
// additional constraint on the exact two clock samples in this calculation.
pub proof fn gate_is_insufficient()
    ensures left(250000000000,100,200)!=left(250000000000,110,200),
{}

}
