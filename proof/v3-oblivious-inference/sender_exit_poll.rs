//! The stopped one-descriptor exit poll in the gated V3 receiver.
//! Verify with "verus --crate-type=lib sender_exit_poll.rs".
use vstd::prelude::*;

verus! {

// Keep event order separate from the finite-resolution monotonic clock.
// Ordinals count events in the complete history, including unrelated host
// and addressed events. A cut includes every event whose ordinal is < cut.
pub struct Point { pub ordinal: nat, pub ns: nat }
pub enum Outcome { Timeout, Mask(u16), Error(int) }
pub struct Attempt {
    pub fd: nat,
    pub entry: Point,
    pub returned: Option<(Point, Outcome)>,
}
pub struct Request { pub ns: nat, pub fd: nat, pub events: u16, pub timeout_ms: nat }
pub struct PollView { pub request: Option<Request>, pub response: Option<(nat, Outcome)> }

pub open spec fn poll_view(attempt: Option<Attempt>, cut: nat) -> PollView {
    match attempt {
        Some(a) if a.entry.ordinal < cut => PollView {
            request: Some(Request { ns: a.entry.ns, fd: a.fd, events: 1, timeout_ms: 250000 }),
            response: match a.returned {
                Some((p, outcome)) if p.ordinal < cut => Some((p.ns, outcome)),
                _ => None,
            },
        },
        _ => PollView { request: None, response: None },
    }
}

// The positive credentialed branch calls poll only after receipt publication.
// Errors include exceptions reaching the wrapper. Intermediate kernel calls,
// including EINTR, belong to the rest of the stopped view.
pub open spec fn ordered(a: Attempt) -> bool {
    match a.returned {
        Some((p, _)) => a.entry.ordinal < p.ordinal && a.entry.ns <= p.ns,
        None => true,
    }
}

pub open spec fn readable(outcome: Outcome) -> bool {
    match outcome { Outcome::Mask(m) => (m & 1u16) == 1u16, _ => false }
}

// A selected sender (positive credentialed receipt), a readable pidfd, and
// separately observed child success are the guards preceding the cover send.
// A successful send, its timestamp and the recipient's actual reads are
// subsequent events. An externally interrupted execution can stop at any cut.
pub open spec fn may_send(selected: bool, a: Option<Attempt>, status: Option<(Point, int)>,
                           cut: nat) -> bool {
    selected && match (a, status) {
        (Some(attempt), Some((sample, code))) => match attempt.returned {
            Some((p, outcome)) => attempt.entry.ordinal < p.ordinal
                && p.ordinal < sample.ordinal && sample.ordinal < cut && code == 0 && readable(outcome),
            None => false,
        },
        _ => false,
    }
}

pub proof fn send_at_stop(selected: bool, a: Option<Attempt>, status: Option<(Point, int)>, cut: nat)
    ensures may_send(selected, a, status, cut) ==> ({
        let v = poll_view(a, cut);
        &&& selected && v.request.is_some() && v.response.is_some()
        &&& readable(v.response.unwrap().1)
        &&& status.is_some() && status.unwrap().1 == 0 && status.unwrap().0.ordinal < cut
    }),
{}

// Preserve the full stopped row, including fd and both clock readings.
// Hidden future poll returns and same-tick event orders beyond the cut
// have no influence. Each execution may stop at a different ordinal.
pub proof fn compare_stops(l: Attempt, r: Attempt, lc: nat, rc: nat)
    requires ordered(l), ordered(r),
    ensures (poll_view(Some(l), lc) == poll_view(Some(r), rc)) == ({
        let le = l.entry.ordinal < lc;
        let re = r.entry.ordinal < rc;
        let lr = l.returned matches Some((p, _)) && p.ordinal < lc;
        let rr = r.returned matches Some((p, _)) && p.ordinal < rc;
        &&& le == re
        &&& le ==> l.entry.ns == r.entry.ns && l.fd == r.fd
        &&& lr == rr
        &&& lr ==> l.returned.unwrap().0.ns == r.returned.unwrap().0.ns
                    && l.returned.unwrap().1 == r.returned.unwrap().1
    }),
{}

pub proof fn reap_mask_witness(entry: Point, end: Point, fd: nat, cut: nat)
    requires entry.ordinal < end.ordinal, end.ordinal < cut, entry.ns <= end.ns,
    ensures ({
        let zombie = Attempt { entry, fd, returned: Some((end, Outcome::Mask(1))) };
        let reaped = Attempt { entry, fd, returned: Some((end, Outcome::Mask(17))) };
        &&& readable(Outcome::Mask(1)) && readable(Outcome::Mask(17))
        &&& poll_view(Some(zombie), cut) != poll_view(Some(reaped), cut)
        &&& poll_view(Some(zombie), end.ordinal) == poll_view(Some(reaped), end.ordinal)
    }),
{
    assert((17u16 & 1u16) == 1u16) by(bit_vector);
    assert((1u16 & 1u16) == 1u16) by(bit_vector);
}

// Keep every other member of the joint stopped view as the generic history.
// This transformation changes precisely the returned mask 17 to mask 1;
// before return, timeouts, exceptions and every other mask are singletons.
pub open spec fn mask_cell<H>(history: H, v: PollView) -> ((H, PollView), bool) {
    match v.response {
        Some((ns, Outcome::Mask(17))) => (
            (history, PollView { request: v.request, response: Some((ns, Outcome::Mask(1))) }),
            true,
        ),
        _ => ((history, v), false),
    }
}

pub open spec fn recover<H>(cell: ((H, PollView), bool)) -> (H, PollView) {
    let (history, v) = cell.0;
    match v.response {
        Some((ns, Outcome::Mask(1))) if cell.1 => (
            history, PollView { request: v.request, response: Some((ns, Outcome::Mask(17))) },
        ),
        _ => (history, v),
    }
}

pub proof fn exact_partition<H>(history: H, v: PollView, other: H, w: PollView)
    ensures recover(mask_cell(history,v)) == (history,v),
        (mask_cell(history,v) == mask_cell(other,w)) == ((history,v) == (other,w)),
        mask_cell(history,v).0 == mask_cell(other,w).0 && v != w ==> ({
            &&& history == other && v.request == w.request
            &&& v.response.is_some() && w.response.is_some()
            &&& v.response.unwrap().0 == w.response.unwrap().0
            &&& (v.response.unwrap().1 == Outcome::Mask(17) && w.response.unwrap().1 == Outcome::Mask(1))
                || (v.response.unwrap().1 == Outcome::Mask(1) && w.response.unwrap().1 == Outcome::Mask(17))
        }),
{}

// Exact additional distinguishing advantage from separating POLLIN (1) and
// POLLIN|POLLHUP (17) within otherwise identical complete stopped views.
// Other outcomes, including every other mask, remain in singleton groups.
// For each such singleton, put its entire mass in the first component.
// Each group key retains every other visible observation and its order.
// Original marginals may have unequal mass on a group.
pub type Mass = (real, real);
pub type Law = spec_fn(nat) -> Mass;
pub type Test = spec_fn(nat) -> (bool, bool);

pub open spec fn positive(x: real) -> real { if x > 0real { x } else { 0real } }
pub open spec fn smaller(x: real, y: real) -> real { if x < y { x } else { y } }

pub open spec fn cancellation(x: real, y: real) -> real {
    smaller(positive(x), positive(-y)) + smaller(positive(-x), positive(y))
}

pub proof fn split_gain(x: real, y: real)
    ensures positive(x) + positive(y) == positive(x+y) + cancellation(x,y),
{}

// Signed left-minus-right acceptance gap. Extremizing this suffices for
// normalized laws because the complementary test reverses the sign.
pub open spec fn gap(n: nat, l: Law, r: Law, test: Test) -> real decreases n {
    if n == 0 { 0real } else {
        let i = (n-1) as nat;
        gap(i,l,r,test)
            + (if test(i).0 { l(i).0-r(i).0 } else { 0real })
            + (if test(i).1 { l(i).1-r(i).1 } else { 0real })
    }
}

pub open spec fn best(l: Law, r: Law, split: bool) -> Test {
    |i:nat| if split {
        (l(i).0 > r(i).0, l(i).1 > r(i).1)
    } else {
        let common = l(i).0 + l(i).1 > r(i).0 + r(i).1;
        (common, common)
    }
}

pub open spec fn gain(n: nat, l: Law, r: Law) -> real decreases n {
    if n == 0 { 0real } else {
        let i = (n-1) as nat;
        gain(i,l,r) + cancellation(l(i).0-r(i).0, l(i).1-r(i).1)
    }
}

pub proof fn optimum(n: nat, l: Law, r: Law, test: Test, split: bool)
    requires !split ==> forall|i:nat| i < n ==> (#[trigger] test(i)).0 == test(i).1,
    ensures gap(n,l,r,test) <= gap(n,l,r,best(l,r,split)),
    decreases n,
{
    if n > 0 {
        let i = (n-1) as nat;
        optimum(i,l,r,test,split);
        if !split { assert(test(i).0 == test(i).1); }
    }
}

pub open spec fn complement(test: Test) -> Test {
    |i:nat| (!test(i).0, !test(i).1)
}

pub proof fn complement_gap(n: nat, l: Law, r: Law, test: Test)
    ensures gap(n,l,r,test) + gap(n,l,r,complement(test)) == gap(n,l,r,|_:nat|(true,true)),
    decreases n,
{
    if n > 0 { complement_gap((n-1) as nat,l,r,test); }
}

// The all-accept gap is zero for two normalized original laws. This proves
// the optimum bounds both signs of every test and is attained by best().
pub proof fn absolute_optimum(n: nat, l: Law, r: Law, test: Test, split: bool)
    requires gap(n,l,r,|_:nat|(true,true)) == 0real,
        !split ==> forall|i:nat| i < n ==> (#[trigger] test(i)).0 == test(i).1,
    ensures -gap(n,l,r,best(l,r,split)) <= gap(n,l,r,test) <= gap(n,l,r,best(l,r,split)),
{
    optimum(n,l,r,test,split);
    complement_gap(n,l,r,test);
    if !split {
        assert forall|i:nat| i < n implies
            (#[trigger] complement(test)(i)).0 == complement(test)(i).1 by {
            assert(test(i).0 == test(i).1);
        }
    }
    optimum(n,l,r,complement(test),split);
}

pub proof fn exact_mask_cost(n: nat, l: Law, r: Law)
    ensures gap(n,l,r,best(l,r,true)) == gap(n,l,r,best(l,r,false)) + gain(n,l,r),
    decreases n,
{
    if n > 0 {
        let i = (n-1) as nat;
        exact_mask_cost(i,l,r);
        split_gain(l(i).0-r(i).0, l(i).1-r(i).1);
    }
}

}
