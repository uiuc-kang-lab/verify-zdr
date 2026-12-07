//! One request/session projected from a common physical retirement stream.
//! Other work can interleave freely. Each charged run has one physical owner.
use vstd::prelude::*;
verus! {
#[derive(PartialEq, Eq)]
pub enum Phase { Before, Open, Queued, Running, Returned, Terminated, Joined, Sealed, Delivered, Signed }
pub enum Event {
    Other(nat), Open, AuthenticatedJob, BeginGenerate, GenerateRun(nat),
    EndGenerate, Skip, Terminate, Join, Seal, Deliver, Sign,
}
pub struct State {
    pub phase: Phase,
    pub all: nat,
    pub open: nat,
    pub model: nat,
    pub sign: nat,
}
// Gen runs may contain callees. Every instruction is counted once.
pub open spec fn step(s: State, e: Event, t: State) -> bool {
    match e {
        Event::Other(n) => t == (State { all: s.all+n, ..s }),
        Event::GenerateRun(n) => s.phase == Phase::Running &&
            t == (State { all: s.all+n, model: s.model+n, ..s }),
        Event::Open => s.phase == Phase::Before &&
            t == (State { phase: Phase::Open, open: s.all, ..s }),
        Event::Sign => s.phase == Phase::Delivered &&
            t == (State { phase: Phase::Signed, sign: s.all, ..s }),
        _ => {
            let next = match (s.phase, e) {
                (Phase::Open, Event::AuthenticatedJob) => Some(Phase::Queued),
                (Phase::Queued, Event::BeginGenerate) => Some(Phase::Running),
                (Phase::Running, Event::EndGenerate) => Some(Phase::Returned),
                (Phase::Queued, Event::Skip) => Some(Phase::Returned),
                (Phase::Returned, Event::Terminate) => Some(Phase::Terminated),
                (Phase::Terminated, Event::Join) => Some(Phase::Joined),
                (Phase::Joined, Event::Seal) => Some(Phase::Sealed),
                (Phase::Sealed, Event::Deliver) => Some(Phase::Delivered),
                _ => None,
            };
            next.is_some() && t == (State { phase: next.unwrap(), ..s })
        },
    }
}
pub open spec fn inv(s: State) -> bool {
    &&& s.phase == Phase::Before ==> s.model == 0
    &&& s.phase != Phase::Before ==> s.open+s.model <= s.all
    &&& s.phase == Phase::Signed ==> s.open+s.model <= s.sign <= s.all
}
pub proof fn physical_credit(states: Seq<State>, events: Seq<Event>)
    requires states.len()==events.len()+1, states[0].phase==Phase::Before, states[0].model==0,
        forall|i:int| 0<=i<events.len() ==> #[trigger] step(states[i],events[i],states[i+1]),
    ensures inv(states.last()), states.last().phase==Phase::Signed ==>
        states.last().open+states.last().model <= states.last().sign,
    decreases events.len(),
{
    if events.len()>0 {
        let i=events.len() as int-1;
        assert forall|k:int| 0<=k<events.drop_last().len() implies
            #[trigger] step(states.drop_last()[k],events.drop_last()[k],states.drop_last()[k+1]) by {
            assert(step(states[k],events[k],states[k+1]));
        }
        physical_credit(states.drop_last(),events.drop_last());
        assert(states.drop_last().last()==states[i]);
        assert(step(states[i],events[i],states[i+1]));
        match events[i] {
            Event::Other(_) | Event::GenerateRun(_) | Event::Open | Event::Sign => {},
            _ => { match states[i].phase { _ => {} } },
        }
    }
}
}
