//! Score both V2 packet arms with the exact serial direct-return driver.
use crate::{auxiliary as aux, branch, direct_receive as direct, gap, host_composition as combined, hybrid, native_scored as native,
    partial_application as partial, serial_timing as serial, timing_session as timed, typed_application as typed};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, two, workers as w};
use vstd::prelude::*;

verus! {

use crate::timing_application::{Arm, ArmCuts, Reserve};

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>, source: direct::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
) -> typed::Experiment<serial::Session<B, C, G, K, Q, V>, Z, timed::Action<Q>, timed::Public<V>, aux::Private> {
    direct::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, roster, body, epoch, address, fuel)
}

pub proof fn enrolled_experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>, source: direct::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
)
    ensures ({
        let game = experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, roster, body, epoch, address, fuel);
        &&& game.initial.gate.epoch == epoch && game.initial.gate.address == address
        &&& game.initial.gate.pending.is_none() && game.initial.gate.mode == crate::serial::Mode::Open
        &&& game.driver == direct::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source)
    }),
{}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>, source: direct::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
    real_arm: Arm<L, M, Z, Q, V>, ideal_arm: Arm<R, I, Z, Q, V>,
    real_cuts: ArmCuts<X, L, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_cuts: ArmCuts<Y, R, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    real_covered: spec_fn((w::Rows, X)) -> bool, ideal_covered: spec_fn((w::Rows, Y)) -> bool,
    real_reserve: Reserve<L, M, Q, V>, ideal_reserve: Reserve<R, I, Q, V>, precision: nat, caps: Seq<nat>,
)
    requires
        branch::arm_certificate(real_arm, real_reserve, p.policy, p.test),
        branch::arm_certificate(ideal_arm, ideal_reserve, p.policy, p.test),
        partial::covered_rows::<N, _, _, _, _, _, _, _, _>(
            experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, roster, body, epoch, address, fuel),
            real_arm, real_cuts, real_covered, true),
        partial::covered_rows::<N, _, _, _, _, _, _, _, _>(
            experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, roster, body, epoch, address, fuel),
            ideal_arm, ideal_cuts, ideal_covered, false),
        precision > 0, support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(roster, seq![], direct::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source),
            serial::State { timed: timed::initial(body), gate: crate::serial::initial(epoch, address) },
            fuel, precision, caps),
    ensures ({
        let game = experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, roster, body, epoch, address, fuel);
        let driver = direct::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source);
        let initial = serial::State { timed: timed::initial(body), gate: crate::serial::initial(epoch, address) };
        let packet = rate::packet::<N, _>(roster, driver, initial, fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, p.policy, p.test);
        let b = branch::counts(ideal_arm, ideal_reserve, p.policy, p.test);
        let budget = gap::numerator(a, b, packet,
            partial::slack(game, real_arm, real_cuts, real_covered),
            partial::slack(game, ideal_arm, ideal_cuts, ideal_covered));
        &&& game.initial.timed.base.inner.outstanding.is_none() && game.initial.timed.base.last_sample.is_none()
        &&& game.initial.gate.epoch == epoch && game.initial.gate.address == address
        &&& game.initial.gate.pending.is_none() && game.initial.gate.mode == crate::serial::Mode::Open
        &&& game.driver == driver && game.policy == p.policy && game.test == p.test
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= budget
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= budget
    }),
{
    let game = experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, roster, body, epoch, address, fuel);
    enrolled_experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, roster, body, epoch, address, fuel);
    timed::clean_initial(body);
    partial::application::<N, _, _, _, _, _, _, _, _, _, _, _>(game, real_arm, ideal_arm,
        real_cuts, ideal_cuts, real_covered, ideal_covered, real_reserve, ideal_reserve, precision, caps);
}

} // verus!
