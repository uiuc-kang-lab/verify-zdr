//! Public transport projection of a single, fixed-width, slotted response.
//! Ciphertext contents and the client's private delivery are separate obligations.
use vstd::prelude::*;
verus! {

#[derive(PartialEq, Eq)]
pub enum PublicStep { Waiting, Stopped, Complete, Wrote(nat) }

pub struct Turn {
    pub tick: nat,
    pub capacity: nat,
    pub stop: bool,
}

// ready_at is the time at which a complete sealed response becomes available.
// A missed slot is outside the on-time theorem.
pub open spec fn step(slot: nat, ready_at: nat, left: nat, t: Turn) -> PublicStep {
    if t.stop { PublicStep::Stopped }
    else if left == 0 { PublicStep::Complete }
    else if t.tick < slot || t.tick < ready_at || t.capacity == 0 { PublicStep::Waiting }
    else { PublicStep::Wrote(if t.capacity < left { t.capacity } else { left }) }
}

pub open spec fn advance(journal: Seq<PublicStep>, o: PublicStep) -> Seq<PublicStep> {
    journal.push(o)
}

pub type Policy = spec_fn(Seq<PublicStep>) -> Turn;

pub open spec fn run(slot: nat, ready_at: nat, left: nat, history: Seq<PublicStep>, host: Policy, fuel: nat)
    -> Seq<PublicStep>
    decreases fuel,
{
    if fuel == 0 { history } else {
        let o = step(slot, ready_at, left, host(history));
        let next = advance(history, o);
        match o {
            PublicStep::Stopped | PublicStep::Complete => next,
            PublicStep::Waiting => run(slot, ready_at, left, next, host, (fuel-1) as nat),
            PublicStep::Wrote(n) => run(slot, ready_at, (left-n) as nat, next, host, (fuel-1) as nat),
        }
    }
}

pub proof fn on_time(slot: nat, a: nat, b: nat, left: nat, h: Seq<PublicStep>, host: Policy, fuel: nat)
    requires a <= slot, b <= slot,
    ensures run(slot,a,left,h,host,fuel) == run(slot,b,left,h,host,fuel),
    decreases fuel,
{
    if fuel > 0 {
        let t = host(h);
        let o = step(slot,a,left,t);
        assert(o == step(slot,b,left,t));
        match o {
            PublicStep::Stopped | PublicStep::Complete => {},
            PublicStep::Waiting => on_time(slot,a,b,left,advance(h,o),host,(fuel-1) as nat),
            PublicStep::Wrote(n) => on_time(slot,a,b,(left-n) as nat,advance(h,o),host,(fuel-1) as nat),
        }
    }
}

// Illustrative two-output-token contract. All times here are nanoseconds
// since the final padded request read. The budget coefficients are assumptions.
pub open spec fn ready_budget_ns(prompt_bytes: nat) -> nat {
    1_800_000_000 + 5_000_000 * prompt_bytes + 80_000_000
}

// A ready ideal writer at time zero needs only the public slot and fixed width.
// Its transport policy can adapt to every previously observed step.
pub proof fn capped_prompt_release(
    prompt: Seq<u8>, ready_ns: nat, history: Seq<PublicStep>, host: Policy, fuel: nat,
    accepts: spec_fn(Seq<PublicStep>) -> bool,
)
    requires
        prompt.len() <= 64,
        ready_ns <= ready_budget_ns(prompt.len()),
    ensures ({
        let actual = run(2_200_000_000, ready_ns, 61_474, history, host, fuel);
        let ideal = run(2_200_000_000, 0, 61_474, history, host, fuel);
        actual == ideal && accepts(actual) == accepts(ideal)
    }),
{
    assert(ready_ns <= 2_200_000_000);
    on_time(2_200_000_000, ready_ns, 0, 61_474, history, host, fuel);
}

pub proof fn missed_slot_is_visible(slot: nat, a: nat, b: nat)
    requires a <= slot < b,
    ensures ({
        let t = Turn { tick: slot, capacity: 1, stop: false };
        step(slot,a,1,t) != step(slot,b,1,t)
    }),
{}

// Exact readiness criterion against an always-ready ideal writer, for every
// adaptive host of this transport model and a nonempty response frame.
pub proof fn universal_slot_criterion(slot: nat, ready: nat)
    ensures (ready <= slot) <==> (forall|h: Seq<PublicStep>, host: Policy, fuel: nat|
        #[trigger] run(slot,ready,61_474,h,host,fuel) == run(slot,0,61_474,h,host,fuel)),
{
    if ready <= slot {
        assert forall|h: Seq<PublicStep>, host: Policy, fuel: nat|
            #[trigger] run(slot,ready,61_474,h,host,fuel) == run(slot,0,61_474,h,host,fuel) by {
            on_time(slot,ready,0,61_474,h,host,fuel);
        }
    } else {
        let h = Seq::<PublicStep>::empty();
        reveal_with_fuel(run, 2);
        let host = |_h: Seq<PublicStep>| Turn { tick: slot, capacity: 1, stop: false };
        assert(run(slot,ready,61_474,h,host,1) == h.push(PublicStep::Waiting));
        assert(run(slot,0,61_474,h,host,1) == h.push(PublicStep::Wrote(1)));
        assert(h.push(PublicStep::Waiting)[0] != h.push(PublicStep::Wrote(1))[0]);
        assert(run(slot,ready,61_474,h,host,1) != run(slot,0,61_474,h,host,1));
    }
}

// Only a live positive-capacity turn at or after the slot but before
// readiness can expose a late writer. Inspect the ideal path up to its stop.
pub open spec fn exposed(slot: nat, ready: nat, left: nat, h: Seq<PublicStep>, host: Policy, fuel: nat)
    -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        let t = host(h);
        let o = step(slot,0,left,t);
        let next = h.push(o);
        match o {
            PublicStep::Stopped | PublicStep::Complete => false,
            PublicStep::Waiting => exposed(slot,ready,left,next,host,(fuel-1) as nat),
            PublicStep::Wrote(n) => t.tick < ready ||
                exposed(slot,ready,(left-n) as nat,next,host,(fuel-1) as nat),
        }
    }
}

proof fn retains_prefix(slot: nat, ready: nat, left: nat, h: Seq<PublicStep>, host: Policy, fuel: nat, i: int)
    requires 0 <= i < h.len(),
    ensures ({
        let j = run(slot,ready,left,h,host,fuel);
        i < j.len() && j[i] == h[i]
    }),
    decreases fuel,
{
    if fuel > 0 {
        let o = step(slot,ready,left,host(h));
        let next = h.push(o);
        match o {
            PublicStep::Stopped | PublicStep::Complete => {},
            PublicStep::Waiting => retains_prefix(slot,ready,left,next,host,(fuel-1) as nat,i),
            PublicStep::Wrote(n) => retains_prefix(slot,ready,(left-n) as nat,next,host,(fuel-1) as nat,i),
        }
    }
}

pub proof fn exposure_criterion(slot: nat, ready: nat, left: nat, h: Seq<PublicStep>, host: Policy, fuel: nat)
    ensures exposed(slot,ready,left,h,host,fuel) <==>
        (run(slot,ready,left,h,host,fuel) != run(slot,0,left,h,host,fuel)),
    decreases fuel,
{
    if fuel > 0 {
        let t = host(h);
        let o = step(slot,0,left,t);
        let next = h.push(o);
        let rest = (fuel-1) as nat;
        match o {
            PublicStep::Stopped | PublicStep::Complete => {},
            PublicStep::Waiting => exposure_criterion(slot,ready,left,next,host,rest),
            PublicStep::Wrote(n) => {
                if t.tick < ready {
                    let wait = h.push(PublicStep::Waiting);
                    let i = h.len() as int;
                    retains_prefix(slot,ready,left,wait,host,rest,i);
                    retains_prefix(slot,0,(left-n) as nat,next,host,rest,i);
                    assert(wait[i] != next[i]);
                } else {
                    exposure_criterion(slot,ready,(left-n) as nat,next,host,rest);
                }
            },
        }
    }
}
}
