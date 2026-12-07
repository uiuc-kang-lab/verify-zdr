//! Charge unresolved early terminal receives in both exact serial packet arms.
use crate::{auxiliary as aux, branch, direct_receive as direct, gap, host_composition as combined, hybrid, native_scored as native,
    machine as m, packet_chunks as chunks, partial_application as partial, prepending_terminal as stop,
    serial_timing as serial, timing_session as timed, typed_application as typed};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, two, workers as w};
use vstd::prelude::*;

verus! {

use crate::timing_application::{Arm, ArmCuts, Reserve};

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>, source: direct::Source<Q, V>,
    terminal: stop::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
) -> typed::Experiment<serial::Session<B, C, G, K, Q, V>, Z, timed::Action<Q>, timed::Public<V>, aux::Private> {
    stop::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal, roster, body, epoch, address, fuel)
}

pub proof fn enrolled_experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>, source: direct::Source<Q, V>,
    terminal: stop::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
)
    ensures ({
        let game = experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal, roster, body, epoch, address, fuel);
        &&& game.initial.gate.epoch == epoch && game.initial.gate.address == address
        &&& game.initial.gate.pending.is_none() && game.initial.gate.mode == crate::serial::Mode::Open
        &&& game.driver == stop::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal)
    }),
{}

pub open spec fn terminal_covered<N: noise::Primitives, D: Hash, P: Primitives, X, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, terminal: stop::Source<Q, V>,
    game: typed::Experiment<serial::Session<B, C, G, K, Q, V>, Z, timed::Action<Q>, timed::Public<V>, aux::Private>,
    original: spec_fn((w::Rows, X)) -> bool, bit: bool,
) -> spec_fn((w::Rows, X)) -> bool {
    |row: (w::Rows, X)| {
        let channels = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        let at = chunks::Cursor { state: m::initial(game.initial, channels.len()), remaining: game.fuel };
        &&& original(row)
        &&& forall|n: nat| n <= game.fuel ==> {
            let cut = #[trigger] chunks::advance(channels, game.driver, at, n);
            stop::coverage_admissible::<D, _, _, _, _, _, _, _, _>(p, terminal, cut.state.local)
        }
    }
}

pub proof fn unresolved_is_uncovered<N: noise::Primitives, D: Hash, P: Primitives, X, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, terminal: stop::Source<Q, V>,
    game: typed::Experiment<serial::Session<B, C, G, K, Q, V>, Z, timed::Action<Q>, timed::Public<V>, aux::Private>,
    original: spec_fn((w::Rows, X)) -> bool, bit: bool, row: (w::Rows, X), n: nat,
)
    requires n <= game.fuel && ({
        let channels = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        let at = chunks::Cursor { state: m::initial(game.initial, channels.len()), remaining: game.fuel };
        !stop::coverage_admissible::<D, _, _, _, _, _, _, _, _>(p, terminal,
            chunks::advance(channels, game.driver, at, n).state.local)
    }),
    ensures !terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, original, bit)(row),
{}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>, source: direct::Source<Q, V>,
    terminal: stop::Source<Q, V>, roster: hybrid::Roster,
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
            experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal, roster, body, epoch, address, fuel),
            real_arm, real_cuts, terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal,
                experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal, roster, body, epoch, address, fuel),
                real_covered, true), true),
        partial::covered_rows::<N, _, _, _, _, _, _, _, _>(
            experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal, roster, body, epoch, address, fuel),
            ideal_arm, ideal_cuts, terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal,
                experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal, roster, body, epoch, address, fuel),
                ideal_covered, false), false),
        precision > 0, support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(roster, seq![], stop::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal),
            serial::State { timed: timed::initial(body), gate: crate::serial::initial(epoch, address) },
            fuel, precision, caps),
    ensures ({
        let game = experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal, roster, body, epoch, address, fuel);
        let driver = stop::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal);
        let initial = serial::State { timed: timed::initial(body), gate: crate::serial::initial(epoch, address) };
        let packet = rate::packet::<N, _>(roster, driver, initial, fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, p.policy, p.test);
        let b = branch::counts(ideal_arm, ideal_reserve, p.policy, p.test);
        let budget = gap::numerator(a, b, packet,
            partial::slack(game, real_arm, real_cuts,
                terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, real_covered, true)),
            partial::slack(game, ideal_arm, ideal_cuts,
                terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, ideal_covered, false)));
        &&& game.initial.timed.base.inner.outstanding.is_none() && game.initial.timed.base.last_sample.is_none()
        &&& game.initial.gate.epoch == epoch && game.initial.gate.address == address
        &&& game.initial.gate.pending.is_none() && game.initial.gate.mode == crate::serial::Mode::Open
        &&& game.driver == driver && game.policy == p.policy && game.test == p.test
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= budget
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= budget
    }),
{
    hide(terminal_covered);
    let game = experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal, roster, body, epoch, address, fuel);
    enrolled_experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal, roster, body, epoch, address, fuel);
    timed::clean_initial(body);
    partial::application::<N, _, _, _, _, _, _, _, _, _, _, _>(game, real_arm, ideal_arm,
        real_cuts, ideal_cuts,
        terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, real_covered, true),
        terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, ideal_covered, false),
        real_reserve, ideal_reserve, precision, caps);
}

} // verus!
