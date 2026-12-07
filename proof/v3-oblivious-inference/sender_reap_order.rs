//! Exact positive pidfd exit masks under partial knowledge of final reap order.
//! Verify with "verus --crate-type=lib sender_reap_order.rs".
#[path = "sender_exit_poll.rs"]
mod sender_exit_poll;

use sender_exit_poll::positive;
use vstd::prelude::*;

verus! {

// Source bridge for Linux v6.18.62 fs/pidfs.c:pidfd_poll and fs/select.c:do_pollfd.
// The descriptor is the stable, valid process pidfd returned by the enrolled
// receive. A completed poll registered only for POLLIN. The lookup is the
// *deciding* pid_task() read, not necessarily the first scan in a blocking poll.
// Retained ERR/HUP bits and the requested IN bit are the pollfd's user filter.
pub open spec fn raw_pidfs(task: bool, exited: bool, delayed_leader: bool) -> u16 {
    if !task { 81 } else if exited && !delayed_leader { 65 } else { 0 }
}

pub proof fn positive_mask(task: bool, exited: bool, delayed_leader: bool)
    ensures (raw_pidfs(task,exited,delayed_leader) & 25u16) ==
        (if !task { 17u16 } else if exited && !delayed_leader { 1u16 } else { 0u16 }),
{
    assert((81u16 & 25u16) == 17u16) by(bit_vector);
    assert((65u16 & 25u16) == 1u16) by(bit_vector);
    assert((0u16 & 25u16) == 0u16) by(bit_vector);
}

pub struct Interval { pub lo: nat, pub hi: nat }
pub open spec fn contains(i: Interval, t: nat) -> bool { i.lo <= t <= i.hi }

// Ordinals compare distinct events. A final consuming child wait on the
// ordinary EXIT_DEAD path encloses release_task's detach. A WNOWAIT result,
// a stop report to a tracer, or a later cached status does not identify that
// bracket. Reaping some unrelated worker cannot bracket this sender's detach.
// Task lookup before detach implies a live pid association; after final
// detach that same pidfd will never acquire a replacement task.
pub open spec fn possible(detach: Interval, lookup: Interval, hup: bool) -> bool {
    exists|d:nat,p:nat| contains(detach,d) && contains(lookup,p) && d != p && hup == (d < p)
}

pub proof fn sharp_order(detach: Interval, lookup: Interval, hup: bool)
    requires detach.lo <= detach.hi, lookup.lo <= lookup.hi,
    ensures possible(detach,lookup,hup) ==
        (if hup { detach.lo < lookup.hi } else { lookup.lo < detach.hi }),
{
    if hup && detach.lo < lookup.hi {
        assert(contains(detach,detach.lo) && contains(lookup,lookup.hi));
    }
    if !hup && lookup.lo < detach.hi {
        assert(contains(detach,detach.hi) && contains(lookup,lookup.lo));
    }
}

// The enclosing syscalls give conservative brackets. Ties of wall-clock
// samples cannot establish this order. For a successful readable return the
// decisive poll scan must either see no task or an exited eligible task.
pub proof fn mask_from_brackets(detach: Interval, scan: Interval, d: nat, p: nat,
                               exited: bool, delayed_leader: bool)
    requires contains(detach,d), contains(scan,p), d != p,
        (raw_pidfs(p<d,exited,delayed_leader) & 25u16) != 0u16,
    ensures ({
        let mask = raw_pidfs(p<d,exited,delayed_leader) & 25u16;
        &&& mask == (if d < p {17u16} else {1u16})
        &&& detach.hi <= scan.lo ==> mask == 17u16
        &&& scan.hi <= detach.lo ==> mask == 1u16
        &&& possible(detach,scan,mask == 17u16)
    }),
{
    positive_mask(p<d,exited,delayed_leader);
}

// On a successful cover path with chunked reading, the receiver checks the
// child status after the poll. The launcher collects the staged bytes before
// calling communicate(). If a nonempty byte came from this addressed send,
// both of those candidate final reapers start after the decisive lookup.
// Successful earlier peer-ownership checks required child.poll() == None.
// This lemma needs coverage of every possible consuming reap; notification
// endpoint ownership does not entail such coverage.
pub proof fn nonempty_chunk_order(scan: nat, returned: nat, receiver_wait: nat,
                                  send: nat, chunk: nat, communicate: nat, detach: nat,
                                  exited: bool, delayed_leader: bool)
    requires scan < returned < receiver_wait < send < chunk < communicate,
        receiver_wait <= detach || communicate <= detach,
        (raw_pidfs(scan<detach,exited,delayed_leader) & 25u16) != 0u16,
    ensures (raw_pidfs(scan<detach,exited,delayed_leader) & 25u16) == 1u16,
{
    positive_mask(scan<detach,exited,delayed_leader);
}

// One cell of the otherwise complete stopped transcript, with the distinction
// between masks 1 and 17 erased. The cell totals may differ by arm. Public
// evidence or a partial execution law may bound the mass of its mask-17 rows
// in each arm. Return times, clocks, other waits and addressed reads belong to
// the cell key. No inference from a future reap enters an online simulator.
pub struct Cell { pub total: real, pub hup_lo: real, pub hup_hi: real }
pub open spec fn valid(c: Cell) -> bool { 0real <= c.hup_lo <= c.hup_hi <= c.total }

// Largest signed test gap on the two subcells for a given difference in HUP
// masses. The normalized global laws also cover the opposite sign by taking
// the complement of the test (sender_exit_poll::absolute_optimum).
pub open spec fn split_gap(total_difference: real, hup_difference: real) -> real {
    positive(hup_difference) + positive(total_difference - hup_difference)
}
pub open spec fn greater(a: real, b: real) -> real { if a > b { a } else { b } }

pub proof fn tight_cell_bounds(l: Cell, r: Cell, x: real, y: real)
    requires valid(l), valid(r), l.hup_lo <= x <= l.hup_hi, r.hup_lo <= y <= r.hup_hi,
    ensures ({
        let low = l.hup_lo - r.hup_hi;
        let high = l.hup_hi - r.hup_lo;
        let t = l.total - r.total;
        let near = if low > 0real {low} else if high < 0real {high} else {0real};
        let least = split_gap(t,near);
        let most = greater(split_gap(t,low),split_gap(t,high));
        &&& least <= split_gap(t,x-y) <= most
        &&& (most == split_gap(t,l.hup_lo-r.hup_hi) || most == split_gap(t,l.hup_hi-r.hup_lo))
        &&& ({
            let ry = greater(r.hup_lo,l.hup_lo-near);
            let lx = ry + near;
            &&& r.hup_lo <= ry <= r.hup_hi && l.hup_lo <= lx <= l.hup_hi
            &&& split_gap(t,lx-ry) == least
        })
    }),
{}

// Exact order resolution in every matched cell costs nothing beyond its
// total mass difference. Resolving opposite masks leaves zero overlap there.
pub proof fn resolved_masks(l: real, r: real, left_hup: bool, right_hup: bool)
    requires l >= 0real, r >= 0real,
    ensures split_gap(l-r,(if left_hup {l} else {0real})-(if right_hup {r} else {0real})) ==
        (if left_hup == right_hup { positive(l-r) } else { l }),
{}

}
