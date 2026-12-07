//! Bind the source-licensed pending driver to both weighted exterior arms.
use crate::{auxiliary as aux, branch, causal, envelope as host, host_composition as combined,
    hybrid, machine as m, packet_chunks as chunks, pending_cut as pending, population as pop,
    raw_application as raw, session_application as cuts, typed_application as typed};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, two};
use vstd::prelude::*;

verus! {

pub type Body<B, C, G, K, Q, V> = pending::Body<B, C, G, K, Q, V>;
pub type Policy<Z, Q, V> = aux::Policy<Z, pending::Request<Q>, pending::Notice<V>>;
pub type History<Q, V> = aux::History<pending::Request<Q>, pending::Notice<V>>;
pub type Game<B, C, G, K, Q, V, Z> = cuts::Game<B, C, G, K, pending::Request<Q>, pending::Notice<V>, Z>;
pub type Arm<L, S, Z, Q, V> = cuts::Arm<L, S, Z, pending::Request<Q>, pending::Notice<V>>;
pub type Reserve<L, S, Q, V> = cuts::Reserve<L, S, pending::Request<Q>, pending::Notice<V>>;

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: pending::Setup<P, B, C, G, K, Q, V, Z>, source: pending::Source<K, Q, V>,
    work: pending::Work<Z, Q, V>, pace: pending::Pace<Z, Q, V>, policy: Policy<Z, Q, V>,
    roster: hybrid::Roster, initial: Body<B, C, G, K, Q, V>, fuel: nat,
) -> Game<B, C, G, K, Q, V, Z> {
    typed::Experiment {
        roster, initial, fuel, policy,
        driver: pending::driver::<D, _, _, _, _, _, _, _, _>(p, source, work, pace),
        journal: |s: Body<B, C, G, K, Q, V>| s.history,
        test: p.test,
    }
}

pub open spec fn eligible<P: Primitives, B, C, G, K, Q, V, Z>(
    p: pending::Setup<P, B, C, G, K, Q, V, Z>, source: pending::Source<K, Q, V>,
    pace: pending::Pace<Z, Q, V>, at: chunks::Cursor<Body<B, C, G, K, Q, V>>, action: causal::Action,
) -> bool {
    let s = at.state.local;
    let view = host::host_view(s.history);
    &&& at.remaining > 0 && !s.broken && s.raw.problem.is_none()
    &&& s.held == Some(action)
    &&& s.raw.held matches Some(turn) && pending::turn_action(turn) == action
    &&& pace(p.tape, action, view) == pending::PaceDecision::Pending
    &&& source(s.auxiliary, view, action).is_some()
}

pub proof fn pending_first_return<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: pending::Setup<P, B, C, G, K, Q, V, Z>, source: pending::Source<K, Q, V>,
    work: pending::Work<Z, Q, V>, pace: pending::Pace<Z, Q, V>, policy: Policy<Z, Q, V>,
    roster: hybrid::Roster, initial: Body<B, C, G, K, Q, V>, fuel: nat,
    model: cuts::Model<Body<B, C, G, K, Q, V>>, action: causal::Action,
)
    requires eligible(p, source, pace, model.cursor, action),
        host::host_action(policy, p.tape, model.cursor.state.local.history)
            == Some(aux::Action::Auxiliary(pending::Request::Pending(action))),
    ensures ({
        let game = experiment::<D, _, _, _, _, _, _, _, _>(p, source, work, pace, policy, roster, initial, fuel);
        let at = model.cursor;
        let issued = host::host_action(game.policy, p.tape, at.state.local.history).unwrap();
        let after = chunks::advance(model.channels, game.driver, at, 1);
        let row = pending::pending_row::<Q, V>(action);
        let g = cuts::guide(game);
        let cut = cuts::scan(game.driver, game.journal, model.channels, at);
        &&& cut == (cuts::Cut { cursor: after, steps: 1, row: Some(row) })
        &&& (g.steps)(model, at.state.local.history, issued) == 1
        &&& (g.next)(model, at.state.local.history, issued) == (cuts::Model { cursor: after, ..model }, row.reply)
        &&& after.remaining + 1 == at.remaining
        &&& (game.journal)(after.state.local) == (game.journal)(at.state.local).push(row)
    }),
{
    let at = model.cursor;
    let s = at.state.local;
    let turn = s.raw.held.unwrap();
    let next = source(s.auxiliary, host::host_view(s.history), action).unwrap();
    pending::pending_cut::<D, _, _, _, _, _, _, _, _>(model.channels, p, source, work, pace, at, turn, next);
    let game = experiment::<D, _, _, _, _, _, _, _, _>(p, source, work, pace, policy, roster, initial, fuel);
    let after = chunks::advance(model.channels, game.driver, at, 1);
    let row = pending::pending_row::<Q, V>(action);
    assert(after.state.local.history.len() == s.history.len() + 1);
    assert(after.state.local.history.last() == row);
    reveal_with_fuel(cuts::scan, 1);
}

pub open spec fn licensed_schedule<P: Primitives, B, C, G, K, Q, V, Z>(
    p: pending::Setup<P, B, C, G, K, Q, V, Z>, source: pending::Source<K, Q, V>,
    pace: pending::Pace<Z, Q, V>, game: Game<B, C, G, K, Q, V, Z>,
    model: cuts::Model<Body<B, C, G, K, Q, V>>, history: History<Q, V>, depth: nat,
) -> bool
    decreases depth,
{
    if depth == 0 {
        true
    } else if let Some(action) = host::host_action(game.policy, p.tape, history) {
        &&& (action matches aux::Action::Auxiliary(pending::Request::Pending(raw_action)) ==>
            eligible(p, source, pace, model.cursor, raw_action))
        &&& {
            let cut = cuts::scan(game.driver, game.journal, model.channels, model.cursor);
            match cut.row {
                Some(row) if row.action == action => licensed_schedule(p, source, pace, game,
                    cuts::Model { cursor: cut.cursor, ..model }, history.push(row), (depth - 1) as nat),
                _ => false,
            }
        }
    } else {
        true
    }
}

pub proof fn pending_authorization_required<P: Primitives, B, C, G, K, Q, V, Z>(
    p: pending::Setup<P, B, C, G, K, Q, V, Z>, source: pending::Source<K, Q, V>,
    pace: pending::Pace<Z, Q, V>, game: Game<B, C, G, K, Q, V, Z>,
    model: cuts::Model<Body<B, C, G, K, Q, V>>, history: History<Q, V>, depth: nat, action: causal::Action,
)
    requires depth > 0, licensed_schedule(p, source, pace, game, model, history, depth),
        host::host_action(game.policy, p.tape, history)
            == Some(aux::Action::Auxiliary(pending::Request::Pending(action))),
    ensures eligible(p, source, pace, model.cursor, action),
{
    reveal_with_fuel(licensed_schedule, 1);
}

pub open spec fn covered<N: noise::Primitives, P: Primitives, X, L, B, C, G, K, Q, V, Z>(
    p: pending::Setup<P, B, C, G, K, Q, V, Z>, source: pending::Source<K, Q, V>,
    pace: pending::Pace<Z, Q, V>, game: Game<B, C, G, K, Q, V, Z>,
    arm: Arm<L, Body<B, C, G, K, Q, V>, Z, Q, V>, population: cuts::Population<X, L>, bit: bool,
) -> bool {
    let rows = raw::paired(pop::rows(hybrid::laws(game.roster)), population.kernel);
    let starts = cuts::cuts::<N, _, _, _, _, _, _>(game, population, p.tape, bit).starts;
    &&& cuts::covered::<N, _, _, _, _, _, _>(game, arm, population, p.tape, bit)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> {
        let at = rate::setup(rows[i], starts);
        licensed_schedule(p, source, pace, game, at.right, arm.history, arm.depth)
    }
}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, B, C, G, K, Q, V, Z>(
    p: pending::Setup<P, B, C, G, K, Q, V, Z>, source: pending::Source<K, Q, V>,
    work: pending::Work<Z, Q, V>, pace: pending::Pace<Z, Q, V>, policy: Policy<Z, Q, V>,
    roster: hybrid::Roster, initial: Body<B, C, G, K, Q, V>, fuel: nat,
    real_arm: Arm<L, Body<B, C, G, K, Q, V>, Z, Q, V>, ideal_arm: Arm<R, Body<B, C, G, K, Q, V>, Z, Q, V>,
    real_population: cuts::Population<X, L>, ideal_population: cuts::Population<Y, R>,
    real_reserve: Reserve<L, Body<B, C, G, K, Q, V>, Q, V>, ideal_reserve: Reserve<R, Body<B, C, G, K, Q, V>, Q, V>,
    precision: nat, caps: Seq<nat>,
)
    requires branch::arm_certificate(real_arm, real_reserve, policy, p.test),
        branch::arm_certificate(ideal_arm, ideal_reserve, policy, p.test),
        covered::<N, _, _, _, _, _, _, _, _, _, _>(p, source, pace,
            experiment::<D, _, _, _, _, _, _, _, _>(p, source, work, pace, policy, roster, initial, fuel),
            real_arm, real_population, true),
        covered::<N, _, _, _, _, _, _, _, _, _, _>(p, source, pace,
            experiment::<D, _, _, _, _, _, _, _, _>(p, source, work, pace, policy, roster, initial, fuel),
            ideal_arm, ideal_population, false),
        precision > 0, support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(roster, seq![],
            pending::driver::<D, _, _, _, _, _, _, _, _>(p, source, work, pace), initial, fuel, precision, caps),
    ensures ({
        let actual = pending::driver::<D, _, _, _, _, _, _, _, _>(p, source, work, pace);
        let packet = rate::packet::<N, _>(roster, actual, initial, fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, policy, p.test);
        let b = branch::counts(ideal_arm, ideal_reserve, policy, p.test);
        &&& combined::compatible(a, b, packet)
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
    }),
{
    let game = experiment::<D, _, _, _, _, _, _, _, _>(p, source, work, pace, policy, roster, initial, fuel);
    cuts::covered_cuts::<N, _, _, _, _, _, _>(game, real_arm, real_population, p.tape, true);
    cuts::covered_cuts::<N, _, _, _, _, _, _>(game, ideal_arm, ideal_population, p.tape, false);
    typed::application::<N, _, _, _, _, _, _, _, _, _, _, _>(game, real_arm, ideal_arm,
        cuts::cuts::<N, _, _, _, _, _, _>(game, real_population, p.tape, true),
        cuts::cuts::<N, _, _, _, _, _, _>(game, ideal_population, p.tape, false),
        real_reserve, ideal_reserve, precision, caps);
}

} // verus!
