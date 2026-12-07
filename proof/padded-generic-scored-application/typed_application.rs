//! Compose a certified typed scored driver with both weighted exterior arms.
use crate::{
    branch, deterministic as det, envelope as host, host_composition as combined,
    hybrid, machine as m, packet_chunks as chunks, population as pop, raw_application as raw,
};
use crate::raw_application::packet_rate as rate;
use roster::{noise, support, traffic, two, workers as w};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Experiment<S, T, A, H, E> {
    pub roster: hybrid::Roster,
    pub driver: m::Driver<S>,
    pub initial: S,
    pub fuel: nat,
    pub journal: spec_fn(S) -> host::History<A, H, E>,
    pub policy: host::Policy<T, A, H>,
    pub test: host::Test<T, A, H, E>,
}

#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct ArmCuts<X, L, M, S, T, A, H, E> {
    pub kernel: raw::Kernel<X>,
    pub starts: rate::MapStart<(w::Rows, X), L, M, T>,
    pub copies: nat,
    pub guides: rate::Guides<(w::Rows, X), S, M, A, H, E>,
}

pub open spec fn journal_cuts<S, M, T, A, H, E>(
    game: Experiment<S, T, A, H, E>, guide: chunks::Guide<S, M, A, H, E>,
    channels: Seq<m::Channel>, tape: T, state: M, history: host::History<A, H, E>, depth: nat,
) -> bool
    decreases depth,
{
    let at = (guide.cursor)(state);
    let action = host::host_action(game.policy, tape, history);
    &&& (game.journal)(at.state.local) == history
    &&& if depth == 0 || action.is_none() {
        &&& at.remaining == 0 || (game.driver.choose)(at.state.local).is_none()
        &&& (game.driver.vote)(at.state.local) == (game.test)(tape, (game.journal)(at.state.local))
    } else {
        let a = action.unwrap();
        let steps = (guide.steps)(state, history, a);
        let row = (guide.next)(state, history, a);
        let after = (guide.cursor)(row.0);
        let output = history.push(host::Round { action: a, reply: row.1 });
        &&& (game.driver.choose)(at.state.local).is_some()
        &&& steps > 0
        &&& after == chunks::advance(channels, game.driver, at, steps)
        &&& after.remaining + steps == at.remaining
        &&& forall|i: nat| i < steps ==> (game.journal)(
            (#[trigger] chunks::advance(channels, game.driver, at, i)).state.local) == history
        &&& journal_cuts(game, guide, channels, tape, row.0, output, (depth - 1) as nat)
    }
}

pub proof fn first_return<S, M, T, A, H, E>(
    game: Experiment<S, T, A, H, E>, guide: chunks::Guide<S, M, A, H, E>,
    channels: Seq<m::Channel>, tape: T, state: M, history: host::History<A, H, E>,
    depth: nat, action: A,
)
    requires journal_cuts(game, guide, channels, tape, state, history, depth),
        depth > 0, host::host_action(game.policy, tape, history) == Some(action),
    ensures ({
        let at = (guide.cursor)(state);
        let steps = (guide.steps)(state, history, action);
        let row = (guide.next)(state, history, action);
        let after = (guide.cursor)(row.0);
        &&& steps > 0 && after.remaining + steps == at.remaining
        &&& after == chunks::advance(channels, game.driver, at, steps)
        &&& (game.journal)(after.state.local) == history.push(host::Round { action, reply: row.1 })
        &&& forall|i: nat| i < steps ==> (game.journal)(
            (#[trigger] chunks::advance(channels, game.driver, at, i)).state.local) == history
    }),
{
    reveal_with_fuel(journal_cuts, 2);
}

pub proof fn exact_cuts<S, M, T, A, H, E>(
    game: Experiment<S, T, A, H, E>, guide: chunks::Guide<S, M, A, H, E>,
    channels: Seq<m::Channel>, tape: T, state: M, history: host::History<A, H, E>, depth: nat,
)
    requires journal_cuts(game, guide, channels, tape, state, history, depth)
    ensures chunks::conforms(guide, channels, game.driver, game.policy, tape, game.test, state, history, depth)
    decreases depth,
{
    if depth > 0 {
        if let Some(a) = host::host_action(game.policy, tape, history) {
            let row = (guide.next)(state, history, a);
            let output = history.push(host::Round { action: a, reply: row.1 });
            exact_cuts(game, guide, channels, tape, row.0, output, (depth - 1) as nat);
        }
    }
}

pub open spec fn covered<N: noise::Primitives, X, L, M, S, T, A, H, E>(
    game: Experiment<S, T, A, H, E>, arm: combined::Arm<L, M, T, A, H, E>,
    cuts: ArmCuts<X, L, M, S, T, A, H, E>, bit: bool,
) -> bool {
    let base = pop::rows(hybrid::laws(game.roster));
    let rows = raw::paired(base, cuts.kernel);
    &&& raw::balanced(base, cuts.kernel, cuts.copies)
    &&& arm.starts == rate::starts(rows, cuts.starts)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> ({
        let row = rows[i].0;
        let start = rate::setup(rows[i], cuts.starts);
        let guide = (cuts.guides)(row);
        let channels = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        &&& (guide.cursor)(start.right) == (chunks::Cursor {
            state: m::initial(game.initial, channels.len()), remaining: game.fuel,
        })
        &&& det::agrees(arm.system.right, guide.next, game.policy, start.tape,
            start.right, arm.history, arm.width, arm.depth)
        &&& journal_cuts(game, guide, channels, start.tape, start.right, arm.history, arm.depth)
    })
}

pub proof fn roster_rate<N: noise::Primitives, X, L, M, S, T, A, H, E>(
    game: Experiment<S, T, A, H, E>, arm: combined::Arm<L, M, T, A, H, E>,
    cuts: ArmCuts<X, L, M, S, T, A, H, E>, bit: bool,
)
    requires covered::<N, _, _, _, _, _, _, _, _>(game, arm, cuts, bit)
    ensures ({
        let c = combined::counts(arm, game.policy, game.test);
        let score = hybrid::score::<N, _>(game.roster, seq![], game.driver, game.initial, game.fuel, bit);
        c.modeled * support::mass(hybrid::laws(game.roster)) == score * c.total
    }),
{
    let rows = raw::paired(pop::rows(hybrid::laws(game.roster)), cuts.kernel);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let start = rate::setup(rows[i], cuts.starts);
        let guide = (cuts.guides)(rows[i].0);
        let cs = hybrid::channels::<N>(game.roster, rows[i].0.0, bit) + seq![];
        &&& (guide.cursor)(start.right) == (chunks::Cursor {
            state: m::initial(game.initial, cs.len()), remaining: game.fuel,
        })
        &&& det::agrees(arm.system.right, guide.next, game.policy, start.tape,
            start.right, arm.history, arm.width, arm.depth)
        &&& chunks::conforms(guide, cs, game.driver, game.policy, start.tape, game.test,
            start.right, arm.history, arm.depth)
    }) by {
        let start = rate::setup(rows[i], cuts.starts);
        let guide = (cuts.guides)(rows[i].0);
        let cs = hybrid::channels::<N>(game.roster, rows[i].0.0, bit) + seq![];
        exact_cuts(game, guide, cs, start.tape, start.right, arm.history, arm.depth);
    }
    rate::realizes_from_cuts::<N, _, _, _, _, _, _, _, _>(
        arm, cuts.kernel, cuts.starts, cuts.copies, cuts.guides, game.policy, game.test,
        game.roster, game.driver, game.initial, game.fuel, bit);
    rate::rate::<N, _, _, _, _, _, _, _, _>(
        arm, cuts.kernel, cuts.starts, cuts.copies, game.policy, game.test,
        game.roster, game.driver, game.initial, game.fuel, bit);
}

pub proof fn application<N: noise::Primitives, X, Y, L, R, M, I, S, T, A, H, E>(
    game: Experiment<S, T, A, H, E>,
    real_arm: combined::Arm<L, M, T, A, H, E>, ideal: combined::Arm<R, I, T, A, H, E>,
    real_cuts: ArmCuts<X, L, M, S, T, A, H, E>, ideal_cuts: ArmCuts<Y, R, I, S, T, A, H, E>,
    real_reserve: branch::Reserve<L, M, host::Round<A, H, E>>,
    ideal_reserve: branch::Reserve<R, I, host::Round<A, H, E>>,
    precision: nat, caps: Seq<nat>,
)
    requires branch::arm_certificate(real_arm, real_reserve, game.policy, game.test),
        branch::arm_certificate(ideal, ideal_reserve, game.policy, game.test),
        covered::<N, _, _, _, _, _, _, _, _>(game, real_arm, real_cuts, true),
        covered::<N, _, _, _, _, _, _, _, _>(game, ideal, ideal_cuts, false),
        precision > 0, support::mass(hybrid::laws(game.roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(game.roster, seq![], game.driver,
            game.initial, game.fuel, precision, caps),
    ensures ({
        let packet = rate::packet::<N, _>(game.roster, game.driver, game.initial, game.fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, game.policy, game.test);
        let b = branch::counts(ideal, ideal_reserve, game.policy, game.test);
        &&& combined::compatible(a, b, packet)
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
    }),
{
    roster_rate::<N, _, _, _, _, _, _, _, _>(game, real_arm, real_cuts, true);
    roster_rate::<N, _, _, _, _, _, _, _, _>(game, ideal, ideal_cuts, false);
    hybrid::sensitive::telescope::<N, _>(
        game.roster, seq![], game.driver, game.initial, game.fuel, precision, caps);
    let packet = rate::packet::<N, _>(game.roster, game.driver, game.initial, game.fuel, precision, caps);
    assert(combined::distance(packet.precision * packet.ideal, packet.precision * packet.real)
        == traffic::dist(packet.precision * packet.real, packet.precision * packet.ideal));
    branch::application(real_arm, ideal, real_reserve, ideal_reserve, game.policy, game.test, packet);
}

}
