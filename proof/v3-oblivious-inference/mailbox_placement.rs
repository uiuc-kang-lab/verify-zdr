//! CPU eligibility for an enrolled worker subtree and public relay/collector subtrees.
use vstd::prelude::*;
verus! {

pub struct Task { pub worker: bool, pub cpus: Set<nat> }
pub type Tasks = Map<nat, Task>;
pub enum Event { Fork(nat, nat), Affinity(nat, Set<nat>), Exit(nat), Other }

pub open spec fn fits(core: Set<nat>, t: Task) -> bool {
    if t.worker { t.cpus.subset_of(core) } else { t.cpus.disjoint(core) }
}

pub open spec fn placed(core: Set<nat>, tasks: Tasks) -> bool {
    forall|id: nat| tasks.dom().contains(id) ==> fits(core, #[trigger] tasks[id])
}

pub open spec fn step(m: Tasks, e: Event) -> Tasks {
    match e {
        Event::Fork(parent, child) if m.dom().contains(parent) && !m.dom().contains(child) =>
            m.insert(child, m[parent]),
        Event::Affinity(id, cpus) if m.dom().contains(id) =>
            m.insert(id, Task { worker: m[id].worker, cpus }),
        Event::Exit(id) => m.remove(id),
        _ => m,
    }
}

// Charge only a successful reassignment across the physical core boundary.
// Failed syscalls and preemption change no allowed mask in this model.
pub open spec fn crosses(core: Set<nat>, m: Tasks, e: Event) -> bool {
    match e {
        Event::Affinity(id, cpus) => m.dom().contains(id) && !fits(core, Task { worker: m[id].worker, cpus }),
        _ => false,
    }
}

pub open spec fn run(initial: Tasks, core: Set<nat>, h: Seq<Event>) -> (Tasks, bool)
    decreases h.len()
{
    if h.len() == 0 { (initial, false) } else {
        let (m, bad) = run(initial, core, h.drop_last());
        (step(m, h.last()), bad || crosses(core, m, h.last()))
    }
}

pub proof fn preserved(initial: Tasks, core: Set<nat>, h: Seq<Event>)
    requires placed(core, initial),
    ensures !run(initial, core, h).1 ==> placed(core, run(initial, core, h).0),
    decreases h.len()
{
    if h.len() > 0 {
        let p = h.drop_last();
        preserved(initial, core, p);
        let (m, bad) = run(initial, core, p);
        let e = h.last();
        let next = step(m, e);
        if !bad && !crosses(core, m, e) {
            assert forall|id:nat| next.dom().contains(id) implies fits(core, #[trigger] next[id]) by {
                match e {
                    Event::Fork(parent, child) if m.dom().contains(parent) && !m.dom().contains(child)
                            && id == child => { assert(next[id] == m[parent]); }
                    Event::Affinity(t, _) if m.dom().contains(t) && id == t => {},
                    _ => { assert(next[id] == m[id]); }
                }
            }
        }
    }
}

// Each CPU pick may depend on the entire prefix. Including every hardware
// sibling in core excludes SMT co-location as well as the identical CPU.
pub proof fn dispatch_at_stop(initial: Tasks, core: Set<nat>, h: Seq<Event>, w: nat, r: nat, a: nat, b: nat)
    requires placed(core, initial), ({
        let m = run(initial, core, h).0;
        &&& m.dom().contains(w) && m.dom().contains(r) && m[w].worker && !m[r].worker
        &&& m[w].cpus.contains(a) && m[r].cpus.contains(b)
    }),
    ensures !run(initial, core, h).1 ==> core.contains(a) && !core.contains(b) && a != b,
{
    preserved(initial, core, h);
}
}

// Linux main-stack extent after R. Model page-aligned growth proposals in
// bytes. Failure and exit stay observable in the enclosing host history.
verus! {
pub enum StackEvent { Grow(nat), Exit, Other }

pub open spec fn live_extent(cap: nat, state: Option<nat>, h: Seq<StackEvent>) -> Option<nat>
    decreases h.len()
{
    if h.len() == 0 { state } else {
        let previous = live_extent(cap, state, h.drop_last());
        match (previous, h.last()) {
            (_, StackEvent::Exit) => None,
            (Some(old), StackEvent::Grow(next)) if old < next && next <= cap => Some(next),
            _ => previous,
        }
    }
}

// Synchronous faults may terminate or leave the extent intact. Explicit
// remapping, unlocking or privileged limit changes are outside this model.
pub proof fn fixed_live_stack(cap: nat, h: Seq<StackEvent>)
    ensures live_extent(cap, Some(cap), h) == Some(cap) || live_extent(cap, Some(cap), h).is_none(),
    decreases h.len()
{
    if h.len() > 0 { fixed_live_stack(cap, h.drop_last()); }
}

pub proof fn stack_observation_at_stop(cap: nat, left: Seq<StackEvent>, right: Seq<StackEvent>)
    ensures (live_extent(cap, Some(cap), left) != live_extent(cap, Some(cap), right))
         == (live_extent(cap, Some(cap), left).is_some() != live_extent(cap, Some(cap), right).is_some()),
{
    fixed_live_stack(cap, left);
    fixed_live_stack(cap, right);
}
}
