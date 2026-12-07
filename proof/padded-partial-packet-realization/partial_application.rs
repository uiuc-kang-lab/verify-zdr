//! Join the weighted exterior proof to partially certified original packet rows.
use crate::{adaptive_law as law, branch, deterministic as det, envelope as host, gap,
    host_composition as combined, hybrid, machine as m, packet_chunks as chunks,
    population as pop, raw_application as raw, typed_application as typed};
use crate::raw_application::{packet_rate as rate, partial};
use roster::{noise, support, traffic, two, workers as w};
use vstd::prelude::*;

verus! {

pub open spec fn covered_rows<N: noise::Primitives, X, L, M, S, T, A, H, E>(
    game: typed::Experiment<S, T, A, H, E>, arm: combined::Arm<L, M, T, A, H, E>,
    cuts: typed::ArmCuts<X, L, M, S, T, A, H, E>, covered: spec_fn((w::Rows, X)) -> bool, bit: bool,
) -> bool {
    let base = pop::rows(hybrid::laws(game.roster));
    let rows = raw::paired(base, cuts.kernel);
    &&& raw::balanced(base, cuts.kernel, cuts.copies)
    &&& arm.starts == rate::starts(rows, cuts.starts)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && covered(rows[i].0) ==> ({
        let row = rows[i].0;
        let at = rate::setup(rows[i], cuts.starts);
        let guide = (cuts.guides)(row);
        let cs = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        &&& (guide.cursor)(at.right) == (chunks::Cursor {
            state: m::initial(game.initial, cs.len()), remaining: game.fuel,
        })
        &&& det::agrees(arm.system.right, guide.next, game.policy, at.tape,
            at.right, arm.history, arm.width, arm.depth)
        &&& typed::journal_cuts(game, guide, cs, at.tape, at.right, arm.history, arm.depth)
    })
}

pub open spec fn slack<X, L, M, S, T, A, H, E>(
    game: typed::Experiment<S, T, A, H, E>, arm: combined::Arm<L, M, T, A, H, E>,
    cuts: typed::ArmCuts<X, L, M, S, T, A, H, E>, covered: spec_fn((w::Rows, X)) -> bool,
) -> nat {
    let roster = hybrid::laws(game.roster);
    let rows = raw::paired(pop::rows(roster), cuts.kernel);
    partial::missed(rows, covered) * law::volume(arm.width, arm.depth) * support::mass(roster)
}

proof fn qualified_rate<N: noise::Primitives, X, L, M, S, T, A, H, E>(
    game: typed::Experiment<S, T, A, H, E>, arm: combined::Arm<L, M, T, A, H, E>,
    cuts: typed::ArmCuts<X, L, M, S, T, A, H, E>, covered: spec_fn((w::Rows, X)) -> bool, bit: bool,
)
    requires covered_rows::<N, _, _, _, _, _, _, _, _>(game, arm, cuts, covered, bit),
        host::normalized(arm.system, arm.width),
    ensures gap::rate_gap(combined::counts(arm, game.policy, game.test), support::mass(hybrid::laws(game.roster)),
        hybrid::score::<N, S>(game.roster, seq![], game.driver, game.initial, game.fuel, bit)) <=
        slack(game, arm, cuts, covered),
{
    let rows = raw::paired(pop::rows(hybrid::laws(game.roster)), cuts.kernel);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && covered(rows[i].0) implies ({
        let row = rows[i].0;
        let at = rate::setup(rows[i], cuts.starts);
        let guide = (cuts.guides)(row);
        let cs = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        &&& (guide.cursor)(at.right) == (chunks::Cursor {
            state: m::initial(game.initial, cs.len()), remaining: game.fuel,
        })
        &&& det::agrees(arm.system.right, guide.next, game.policy, at.tape,
            at.right, arm.history, arm.width, arm.depth)
        &&& chunks::conforms(guide, cs, game.driver, game.policy, at.tape, game.test,
            at.right, arm.history, arm.depth)
    }) by {
        let row = rows[i].0;
        let at = rate::setup(rows[i], cuts.starts);
        let cs = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        typed::exact_cuts(game, (cuts.guides)(row), cs, at.tape, at.right, arm.history, arm.depth);
    }
    partial::roster_gap::<N, _, _, _, _, _, _, _, _>(arm, cuts.kernel, cuts.starts, cuts.copies,
        cuts.guides, covered, game.policy, game.test, game.roster, game.driver, game.initial, game.fuel, bit);
}

pub proof fn application<N: noise::Primitives, X, Y, L, R, M, I, S, T, A, H, E>(
    game: typed::Experiment<S, T, A, H, E>, real_arm: combined::Arm<L, M, T, A, H, E>,
    ideal_arm: combined::Arm<R, I, T, A, H, E>,
    real_cuts: typed::ArmCuts<X, L, M, S, T, A, H, E>, ideal_cuts: typed::ArmCuts<Y, R, I, S, T, A, H, E>,
    real_covered: spec_fn((w::Rows, X)) -> bool, ideal_covered: spec_fn((w::Rows, Y)) -> bool,
    real_reserve: branch::Reserve<L, M, host::Round<A, H, E>>,
    ideal_reserve: branch::Reserve<R, I, host::Round<A, H, E>>,
    precision: nat, caps: Seq<nat>,
)
    requires branch::arm_certificate(real_arm, real_reserve, game.policy, game.test),
        branch::arm_certificate(ideal_arm, ideal_reserve, game.policy, game.test),
        covered_rows::<N, _, _, _, _, _, _, _, _>(game, real_arm, real_cuts, real_covered, true),
        covered_rows::<N, _, _, _, _, _, _, _, _>(game, ideal_arm, ideal_cuts, ideal_covered, false),
        precision > 0, support::mass(hybrid::laws(game.roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(game.roster, seq![], game.driver,
            game.initial, game.fuel, precision, caps),
    ensures ({
        let packet = rate::packet::<N, _>(game.roster, game.driver, game.initial, game.fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, game.policy, game.test);
        let b = branch::counts(ideal_arm, ideal_reserve, game.policy, game.test);
        let budget = gap::numerator(a, b, packet,
            slack(game, real_arm, real_cuts, real_covered), slack(game, ideal_arm, ideal_cuts, ideal_covered));
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= budget
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= budget
    }),
{
    let policy = game.policy;
    let test = game.test;
    branch::weighted_tapes(real_arm.system, real_reserve, policy, test, real_arm.starts,
        real_arm.history, real_arm.width, real_arm.depth);
    branch::weighted_tapes(ideal_arm.system, ideal_reserve, policy, test, ideal_arm.starts,
        ideal_arm.history, ideal_arm.width, ideal_arm.depth);
    qualified_rate::<N, _, _, _, _, _, _, _, _>(game, real_arm, real_cuts, real_covered, true);
    qualified_rate::<N, _, _, _, _, _, _, _, _>(game, ideal_arm, ideal_cuts, ideal_covered, false);
    hybrid::sensitive::telescope::<N, _>(game.roster, seq![], game.driver, game.initial, game.fuel, precision, caps);
    let packet = rate::packet::<N, _>(game.roster, game.driver, game.initial, game.fuel, precision, caps);
    assert(combined::distance(packet.precision * packet.ideal, packet.precision * packet.real)
        == traffic::dist(packet.precision * packet.real, packet.precision * packet.ideal));
    gap::combine(branch::counts(real_arm, real_reserve, policy, test),
        branch::counts(ideal_arm, ideal_reserve, policy, test), packet,
        slack(game, real_arm, real_cuts, real_covered), slack(game, ideal_arm, ideal_cuts, ideal_covered));
}

} // verus!
