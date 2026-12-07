//! Exact masses for the instantiated handshake, including its protected handoff.
mod forward;
#[path = "../../tee/boundary/src/finite_oracle.rs"]
mod finite_oracle;
use finite_oracle::{agree, expectation, Law};
use forward::{direct, every_cut, simulated, Cut, PublicPort, Schedule};
use vstd::prelude::*;

verus! {

// A ticket jointly fixes the external observer, initial platform and client
// state, random tapes, budget and any subsequent randomized continuation.
// The terminal test can use the protected state inside that continuation.
pub proof fn equal_mass<P: PublicPort, Ticket>(
    law: Law<Ticket>,
    start: spec_fn(Ticket) -> Cut<P::State, P::Reply>,
    scheduler: spec_fn(Ticket) -> Schedule<P::Command, P::Reply>,
    fuel: spec_fn(Ticket) -> nat,
    payoff: spec_fn(Ticket, Cut<P::State, P::Reply>) -> nat,
)
    ensures expectation(law, |t: Ticket| payoff(t, direct::<P>(scheduler(t), start(t), fuel(t))))
        == expectation(law, |t: Ticket| payoff(t, simulated::<P>(scheduler(t), start(t), fuel(t)))),
{
    let direct_payoff = |t: Ticket| payoff(t, direct::<P>(scheduler(t), start(t), fuel(t)));
    let ideal = |t: Ticket| payoff(t, simulated::<P>(scheduler(t), start(t), fuel(t)));
    assert forall|t: Ticket| #[trigger] direct_payoff(t) == ideal(t) by {
        every_cut::<P>(scheduler(t), start(t), fuel(t));
    }
    agree(law, direct_payoff, ideal);
}

}
