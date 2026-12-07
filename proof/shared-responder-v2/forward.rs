//! A public-port simulator for the shared measured responder experiment.
use vstd::prelude::*;

verus! {

// Commands and replies are the addressed public port values. The trusted
// implementation's abstract state includes its private random tape, cursor,
// platform budget, outstanding calls and protected continuation registry.
pub trait PublicPort: Sized {
    type Command;
    type Reply;
    type State;
    spec fn state(&self) -> Self::State;
    spec fn calls(&self) -> nat;
    spec fn transition(state: Self::State, command: Self::Command) -> (Self::State, Self::Reply);

    fn dispatch(&mut self, command: Self::Command) -> (reply: Self::Reply)
        ensures (final(self).state(), reply) == Self::transition(old(self).state(), command),
                final(self).calls() == old(self).calls() + 1;
}

// One public call, with no sampling, buffering, inspection or retry.
pub fn activate<P: PublicPort>(port: &mut P, command: P::Command) -> (reply: P::Reply)
    ensures (final(port).state(), reply) == (
                activation::<P>(old(port).state(), command).0,
                activation::<P>(old(port).state(), command).1),
            final(port).calls() == old(port).calls() + activation::<P>(old(port).state(), command).2,
{
    port.dispatch(command)
}

// Count actual public dispatches (including denied actions). A halt decision
// does no work. An unfinished platform call can stay pending in the state.
pub struct Cut<S, V> {
    pub protected: S,
    pub history: Seq<V>,
    pub calls: nat,
}

pub type Schedule<A, V> = spec_fn(Seq<V>) -> Option<A>;

pub open spec fn direct<P: PublicPort>(
    schedule: Schedule<P::Command, P::Reply>, cut: Cut<P::State, P::Reply>, fuel: nat,
) -> Cut<P::State, P::Reply>
    decreases fuel,
{
    if fuel == 0 { cut } else {
        match schedule(cut.history) {
            None => cut,
            Some(command) => {
                let (protected, reply) = P::transition(cut.protected, command);
                direct::<P>(schedule, Cut {
                    protected, history: cut.history.push(reply), calls: cut.calls + 1,
                }, (fuel - 1) as nat)
            }
        }
    }
}

// Use the *same* erased transition contract as activate. Its cost is
// specified alongside the state and reply. Neither scheduler sees protected.
pub open spec fn activation<P: PublicPort>(state: P::State, command: P::Command)
    -> (P::State, P::Reply, nat)
{
    let (next, reply) = P::transition(state, command);
    (next, reply, 1)
}

pub open spec fn simulated<P: PublicPort>(
    schedule: Schedule<P::Command, P::Reply>, cut: Cut<P::State, P::Reply>, fuel: nat,
) -> Cut<P::State, P::Reply>
    decreases fuel,
{
    if fuel == 0 { cut } else {
        match schedule(cut.history) {
            None => cut,
            Some(command) => {
                let (protected, reply, cost) = activation::<P>(cut.protected, command);
                simulated::<P>(schedule, Cut {
                    protected, history: cut.history.push(reply), calls: cut.calls + cost,
                }, (fuel - 1) as nat)
            }
        }
    }
}

// Pointwise equality on each common setup and tape implies equality after
// integration against their common law, including correlated device events.
pub proof fn every_cut<P: PublicPort>(
    schedule: Schedule<P::Command, P::Reply>, cut: Cut<P::State, P::Reply>, fuel: nat,
)
    ensures direct::<P>(schedule, cut, fuel) == simulated::<P>(schedule, cut, fuel),
            cut.calls <= simulated::<P>(schedule, cut, fuel).calls <= cut.calls + fuel,
    decreases fuel,
{
    if fuel > 0 {
        if let Some(command) = schedule(cut.history) {
            let (protected, reply) = P::transition(cut.protected, command);
            every_cut::<P>(schedule, Cut {
                protected, history: cut.history.push(reply), calls: cut.calls + 1,
            }, (fuel - 1) as nat);
        }
    }
}
}
