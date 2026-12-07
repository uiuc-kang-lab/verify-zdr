//! Weighted bounds for both optional-ticket arms of the terminal serial tester.
use crate::{auxiliary as aux, direct_receive as direct, gap, host_composition as combined, hybrid,
    machine as m, native_scored as native, optional_arm as arm, packet_chunks as chunks,
    population as pop, prepending_terminal as terminal_step, raw_application as raw,
    serial_timing as serial, timing_session as timed, typed_application as typed};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, traffic, two, workers as w};
use vstd::prelude::*;

verus! {

pub type Game<B, C, G, K, Q, V, Z> = typed::Experiment<
    serial::Session<B, C, G, K, Q, V>, Z, timed::Action<Q>, timed::Public<V>, aux::Private,
>;
pub type Arm<L, M, Q, V> = arm::Arm<L, M, timed::Action<Q>, timed::Public<V>, aux::Private>;

#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Attachment<X, L, M, S, Z, Q, V> {
    pub kernel: raw::Kernel<X>,
    pub map: rate::MapStart<(w::Rows, X), L, M, Z>,
    pub copies: nat,
    pub guides: arm::Guides<(w::Rows, X), S, M, timed::Action<Q>, timed::Public<V>, aux::Private>,
    pub claimed: spec_fn((w::Rows, X)) -> bool,
}

pub open spec fn terminal_covered<N: noise::Primitives, D: Hash, P: Primitives, X, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, terminal: terminal_step::Source<Q, V>, game: Game<B, C, G, K, Q, V, Z>,
    original: spec_fn((w::Rows, X)) -> bool, bit: bool,
) -> spec_fn((w::Rows, X)) -> bool {
    |row: (w::Rows, X)| {
        let channels = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        let at = chunks::Cursor { state: m::initial(game.initial, channels.len()), remaining: game.fuel };
        &&& original(row)
        &&& forall|n: nat| n <= game.fuel ==> {
            let cut = #[trigger] chunks::advance(channels, game.driver, at, n);
            terminal_step::coverage_admissible::<D, _, _, _, _, _, _, _, _>(p, terminal, cut.state.local)
        }
    }
}

pub proof fn unresolved_is_uncovered<N: noise::Primitives, D: Hash, P: Primitives, X, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, terminal: terminal_step::Source<Q, V>, game: Game<B, C, G, K, Q, V, Z>,
    original: spec_fn((w::Rows, X)) -> bool, bit: bool, row: (w::Rows, X), n: nat,
)
    requires ({
        let channels = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        let at = chunks::Cursor { state: m::initial(game.initial, channels.len()), remaining: game.fuel };
        &&& n <= game.fuel
        &&& !terminal_step::coverage_admissible::<D, _, _, _, _, _, _, _, _>(p, terminal,
            chunks::advance(channels, game.driver, at, n).state.local)
    }),
    ensures !terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, original, bit)(row),
{}

pub open spec fn qualifies<N: noise::Primitives, D: Hash, P: Primitives, X, L, M, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, terminal: terminal_step::Source<Q, V>, game: Game<B, C, G, K, Q, V, Z>,
    arm: Arm<L, M, Q, V>, cuts: Attachment<X, L, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>, bit: bool,
) -> bool {
    arm::qualified::<N, _, _, _, _, _, _, _, _>(arm, cuts.kernel, cuts.map, cuts.copies, cuts.guides,
        terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, cuts.claimed, bit),
        game, game.roster, game.initial, game.fuel, bit)
}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>, returns: direct::Source<Q, V>,
    terminal: terminal_step::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
    real_arm: Arm<L, M, Q, V>, ideal_arm: Arm<R, I, Q, V>,
    real_cuts: Attachment<X, L, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_cuts: Attachment<Y, R, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    precision: nat, caps: Seq<nat>,
)
    requires qualifies::<N, D, _, _, _, _, _, _, _, _, _, _, _>(p, terminal,
            terminal_step::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal, roster, body, epoch, address, fuel),
            real_arm, real_cuts, true),
        qualifies::<N, D, _, _, _, _, _, _, _, _, _, _, _>(p, terminal,
            terminal_step::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal, roster, body, epoch, address, fuel),
            ideal_arm, ideal_cuts, false),
        precision > 0, support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(roster, seq![],
            terminal_step::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal),
            serial::State { timed: timed::initial(body), gate: crate::serial::initial(epoch, address) }, fuel, precision, caps),
    ensures ({
        let game = terminal_step::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal, roster, body, epoch, address, fuel);
        let driver = terminal_step::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal);
        let packet = rate::packet::<N, _>(roster, driver, game.initial, fuel, precision, caps);
        let base = pop::rows(hybrid::laws(roster));
        let l = raw::paired(base, real_cuts.kernel);
        let r = raw::paired(base, ideal_cuts.kernel);
        let a = arm::counts(real_arm, l, real_cuts.map, p.policy, p.test);
        let b = arm::counts(ideal_arm, r, ideal_cuts.map, p.policy, p.test);
        let left = terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, real_cuts.claimed, true);
        let right = terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, ideal_cuts.claimed, false);
        let budget = gap::numerator(a, b, packet,
            arm::allowance(l, left, real_arm.width, real_arm.depth, packet.roster),
            arm::allowance(r, right, ideal_arm.width, ideal_arm.depth, packet.roster));
        &&& game.driver == driver && game.policy == p.policy && game.test == p.test
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= budget
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= budget
    }),
{
    hide(terminal_covered);
    let game = terminal_step::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, returns, terminal, roster, body, epoch, address, fuel);
    let base = pop::rows(hybrid::laws(roster));
    let l = raw::paired(base, real_cuts.kernel);
    let r = raw::paired(base, ideal_cuts.kernel);
    let left = terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, real_cuts.claimed, true);
    let right = terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, terminal, game, ideal_cuts.claimed, false);
    arm::attached::<N, _, _, _, _, _, _, _, _>(real_arm, real_cuts.kernel, real_cuts.map, real_cuts.copies,
        real_cuts.guides, left, game, game.roster, game.initial, game.fuel, true);
    arm::attached::<N, _, _, _, _, _, _, _, _>(ideal_arm, ideal_cuts.kernel, ideal_cuts.map, ideal_cuts.copies,
        ideal_cuts.guides, right, game, game.roster, game.initial, game.fuel, false);
    hybrid::sensitive::telescope::<N, _>(roster, seq![], game.driver, game.initial, fuel, precision, caps);
    let packet = rate::packet::<N, _>(roster, game.driver, game.initial, fuel, precision, caps);
    assert(combined::distance(packet.precision * packet.ideal, packet.precision * packet.real)
        == traffic::dist(packet.precision * packet.real, packet.precision * packet.ideal));
    gap::combine(arm::counts(real_arm, l, real_cuts.map, p.policy, p.test),
        arm::counts(ideal_arm, r, ideal_cuts.map, p.policy, p.test), packet,
        arm::allowance(l, left, real_arm.width, real_arm.depth, packet.roster),
        arm::allowance(r, right, ideal_arm.width, ideal_arm.depth, packet.roster));
}

} // verus!
