//! Attach the qualified direct ballot price to both original V2 optional arms.
use crate::{gap, host_composition as combined, hybrid, native_scored as native,
    optional_application as app, optional_arm as arm, population as pop,
    prepending_terminal as terminal_step, raw_application as raw, serial_timing as serial,
    timing_session as timed, direct_receive as direct};
use crate::hybrid::ballots;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support};
use vstd::prelude::*;

verus! {

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>, returns: direct::Source<Q, V>,
    terminal: terminal_step::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
    real_arm: app::Arm<L, M, Q, V>, ideal_arm: app::Arm<R, I, Q, V>,
    real_cuts: app::Attachment<X, L, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_cuts: app::Attachment<Y, R, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    precision: nat, masses: ballots::Masses,
)
    requires ({
        let game = terminal_step::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal,
            roster, body, epoch, address, fuel);
        &&& app::qualifies::<N, D, _, _, _, _, _, _, _, _, _, _, _>(p, terminal, game, real_arm, real_cuts, true)
        &&& app::qualifies::<N, D, _, _, _, _, _, _, _, _, _, _, _>(p, terminal, game, ideal_arm, ideal_cuts, false)
        &&& ballots::qualified::<N, _>(roster, seq![], game.driver, game.initial, fuel, masses)
        &&& precision > 0 && support::mass(hybrid::laws(roster)) > 0
    }),
    ensures ({
        let game = terminal_step::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal,
            roster, body, epoch, address, fuel);
        let packet = ballots::packet::<N,_>(roster, game.driver, game.initial, fuel, precision, masses);
        let base = pop::rows(hybrid::laws(roster));
        let l = raw::paired(base, real_cuts.kernel);
        let r = raw::paired(base, ideal_cuts.kernel);
        let a = arm::counts(real_arm, l, real_cuts.map, p.policy, p.test);
        let b = arm::counts(ideal_arm, r, ideal_cuts.map, p.policy, p.test);
        let left = app::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, real_cuts.claimed, true);
        let right = app::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, ideal_cuts.claimed, false);
        let budget = gap::numerator(a, b, packet,
            arm::allowance(l, left, real_arm.width, real_arm.depth, packet.roster),
            arm::allowance(r, right, ideal_arm.width, ideal_arm.depth, packet.roster));
        &&& packet.fee == precision * ballots::charges::<N>(roster, masses)(seq![])
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= budget
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= budget
    }),
{
    hide(app::terminal_covered);
    let game = terminal_step::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal,
        roster, body, epoch, address, fuel);
    let base = pop::rows(hybrid::laws(roster));
    let l = raw::paired(base, real_cuts.kernel);
    let r = raw::paired(base, ideal_cuts.kernel);
    let left = app::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, real_cuts.claimed, true);
    let right = app::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, ideal_cuts.claimed, false);
    arm::attached::<N, _, _, _, _, _, _, _, _>(real_arm, real_cuts.kernel, real_cuts.map, real_cuts.copies,
        real_cuts.guides, left, game, game.roster, game.initial, game.fuel, true);
    arm::attached::<N, _, _, _, _, _, _, _, _>(ideal_arm, ideal_cuts.kernel, ideal_cuts.map, ideal_cuts.copies,
        ideal_cuts.guides, right, game, game.roster, game.initial, game.fuel, false);
    ballots::packet_bound::<N, _>(roster, game.driver, game.initial, fuel, precision, masses);
    let packet = ballots::packet::<N,_>(roster, game.driver, game.initial, fuel, precision, masses);
    gap::combine(arm::counts(real_arm, l, real_cuts.map, p.policy, p.test),
        arm::counts(ideal_arm, r, ideal_cuts.map, p.policy, p.test), packet,
        arm::allowance(l, left, real_arm.width, real_arm.depth, packet.roster),
        arm::allowance(r, right, ideal_arm.width, ideal_arm.depth, packet.roster));
}

} // verus!
