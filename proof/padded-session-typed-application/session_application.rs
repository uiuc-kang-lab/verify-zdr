//! Reach the first actual typed journal return before applying the weighted bound.
use crate::{
    auxiliary as aux, branch, deterministic as det, envelope as host, held,
    host_composition as combined, hybrid, machine as m, packet_chunks as chunks,
    population as pop, raw_application as raw, scored, session, typed_application as typed,
};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, two, workers as w};
use vstd::prelude::*;

verus! {

pub type State<B, C, G, K, Q, V> = scored::State<B, C, G, K, Q, V>;
pub type Game<B, C, G, K, Q, V, Z> =
    typed::Experiment<State<B, C, G, K, Q, V>, Z, aux::Action<Q>, aux::Public<V>, aux::Private>;

pub struct Model<S> {
    pub channels: Seq<m::Channel>,
    pub cursor: chunks::Cursor<S>,
}

pub struct Cut<S, Q, V> {
    pub cursor: chunks::Cursor<S>,
    pub steps: nat,
    pub row: Option<aux::Round<Q, V>>,
}

pub type Arm<L, S, Z, Q, V> =
    combined::Arm<L, Model<S>, Z, aux::Action<Q>, aux::Public<V>, aux::Private>;
pub type Reserve<L, S, Q, V> = branch::Reserve<L, Model<S>, aux::Round<Q, V>>;
pub type Guide<S, Q, V> =
    chunks::Guide<S, Model<S>, aux::Action<Q>, aux::Public<V>, aux::Private>;
pub type ArmCuts<X, L, S, Z, Q, V> =
    typed::ArmCuts<X, L, Model<S>, S, Z, aux::Action<Q>, aux::Public<V>, aux::Private>;

#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(L)]
pub struct Population<X, L> {
    pub kernel: raw::Kernel<X>,
    pub exterior: spec_fn((w::Rows, X)) -> L,
    pub copies: nat,
}

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>, work: session::Work<Z, Q, V>,
    pace: Option<held::Pace<Z, Q, V>>, roster: hybrid::Roster,
    initial: State<B, C, G, K, Q, V>, fuel: nat,
) -> Game<B, C, G, K, Q, V, Z> {
    typed::Experiment {
        roster, initial, fuel,
        driver: session::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace),
        journal: |s: State<B, C, G, K, Q, V>| s.history,
        policy: p.policy,
        test: p.test,
    }
}

pub proof fn session_identity<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>, work: session::Work<Z, Q, V>,
    pace: Option<held::Pace<Z, Q, V>>, roster: hybrid::Roster,
    initial: State<B, C, G, K, Q, V>, fuel: nat,
)
    ensures experiment::<D, _, _, _, _, _, _, _, _>(p, work, pace, roster, initial, fuel).driver
        == session::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace),
{
    hide(session::driver);
    hide(scored::driver);
}

pub open spec fn scan<S, Q, V>(
    driver: m::Driver<S>, journal: spec_fn(S) -> aux::History<Q, V>,
    channels: Seq<m::Channel>, at: chunks::Cursor<S>,
) -> Cut<S, Q, V>
    decreases at.remaining,
{
    if at.remaining == 0 || (driver.choose)(at.state.local).is_none() {
        Cut { cursor: at, steps: 0, row: None }
    } else {
        let after = chunks::advance(channels, driver, at, 1);
        let old = journal(at.state.local);
        let seen = journal(after.state.local);
        if after.remaining >= at.remaining {
            Cut { cursor: at, steps: 0, row: None }
        } else if old == seen {
            let rest = scan(driver, journal, channels, after);
            Cut { steps: 1 + rest.steps, ..rest }
        } else {
            let reply = seen.last();
            Cut { cursor: after, steps: 1,
                row: if seen == old.push(reply) { Some(reply) } else { None },
            }
        }
    }
}

proof fn slide<S>(channels: Seq<m::Channel>, driver: m::Driver<S>, at: chunks::Cursor<S>, steps: nat)
    requires at.remaining > 0, (driver.choose)(at.state.local).is_some(),
    ensures ({
        let after = chunks::advance(channels, driver, at, 1);
        &&& after.remaining + 1 == at.remaining
        &&& chunks::advance(channels, driver, at, steps + 1) == chunks::advance(channels, driver, after, steps)
    }),
{
    reveal_with_fuel(chunks::advance, 2);
}

pub proof fn first_change<S, Q, V>(
    driver: m::Driver<S>, journal: spec_fn(S) -> aux::History<Q, V>,
    channels: Seq<m::Channel>, at: chunks::Cursor<S>,
)
    ensures ({
        let cut = scan(driver, journal, channels, at);
        &&& cut.cursor == chunks::advance(channels, driver, at, cut.steps)
        &&& cut.cursor.remaining + cut.steps == at.remaining
        &&& forall|i: nat| i < cut.steps ==> journal(
            (#[trigger] chunks::advance(channels, driver, at, i)).state.local) == journal(at.state.local)
        &&& cut.row matches Some(row) ==> cut.steps > 0
            && journal(cut.cursor.state.local) == journal(at.state.local).push(row)
    }),
    decreases at.remaining,
{
    if at.remaining > 0 && (driver.choose)(at.state.local).is_some() {
        slide(channels, driver, at, 0);
        let after = chunks::advance(channels, driver, at, 1);
        if journal(at.state.local) == journal(after.state.local) {
            first_change(driver, journal, channels, after);
            let rest = scan(driver, journal, channels, after);
            slide(channels, driver, at, rest.steps);
            assert forall|i: nat| i < 1 + rest.steps implies journal(
                (#[trigger] chunks::advance(channels, driver, at, i)).state.local) == journal(at.state.local) by {
                if i > 0 {
                    let j = (i - 1) as nat;
                    slide(channels, driver, at, j);
                    assert(chunks::advance(channels, driver, at, i) == chunks::advance(channels, driver, after, j));
                }
            }
        } else {
            assert(chunks::advance(channels, driver, at, 0) == at);
        }
    }
}

pub open spec fn guide<S, Z, Q, V>(
    game: typed::Experiment<S, Z, aux::Action<Q>, aux::Public<V>, aux::Private>,
) -> Guide<S, Q, V> {
    chunks::Guide {
        cursor: |s: Model<S>| s.cursor,
        steps: |s: Model<S>, _, _| scan(game.driver, game.journal, s.channels, s.cursor).steps,
        next: |s: Model<S>, _, action| {
            let cut = scan(game.driver, game.journal, s.channels, s.cursor);
            let reply = match cut.row {
                Some(row) if row.action == action => row.reply,
                _ => host::Reply { host: aux::Public::Unavailable, environment: seq![] },
            };
            (Model { cursor: cut.cursor, ..s }, reply)
        },
    }
}

pub open spec fn schedule<S, Z, Q, V>(
    game: typed::Experiment<S, Z, aux::Action<Q>, aux::Public<V>, aux::Private>,
    tape: Z, s: Model<S>, history: aux::History<Q, V>, depth: nat,
) -> bool
    decreases depth,
{
    let at = s.cursor;
    let action = host::host_action(game.policy, tape, history);
    &&& (game.journal)(at.state.local) == history
    &&& if depth == 0 || action.is_none() {
        &&& at.remaining == 0 || (game.driver.choose)(at.state.local).is_none()
        &&& (game.driver.vote)(at.state.local) == (game.test)(tape, history)
    } else {
        let cut = scan(game.driver, game.journal, s.channels, at);
        match cut.row {
            Some(row) if row.action == action.unwrap() =>
                schedule(game, tape, Model { cursor: cut.cursor, ..s }, history.push(row), (depth - 1) as nat),
            _ => false,
        }
    }
}

pub proof fn scheduled_cuts<S, Z, Q, V>(
    game: typed::Experiment<S, Z, aux::Action<Q>, aux::Public<V>, aux::Private>,
    tape: Z, s: Model<S>, history: aux::History<Q, V>, depth: nat,
)
    requires schedule(game, tape, s, history, depth),
    ensures typed::journal_cuts(game, guide(game), s.channels, tape, s, history, depth),
    decreases depth,
{
    if depth > 0 {
        if let Some(a) = host::host_action(game.policy, tape, history) {
            let at = s.cursor;
            let cut = scan(game.driver, game.journal, s.channels, at);
            assert(at.remaining > 0 && (game.driver.choose)(at.state.local).is_some());
            first_change(game.driver, game.journal, s.channels, at);
            let row = cut.row.unwrap();
            assert(row == (host::Round { action: a, reply: row.reply }));
            scheduled_cuts(game, tape, Model { cursor: cut.cursor, ..s }, history.push(row), (depth - 1) as nat);
        }
    }
}

pub open spec fn cuts<N: noise::Primitives, X, L, S, Z, Q, V>(
    game: typed::Experiment<S, Z, aux::Action<Q>, aux::Public<V>, aux::Private>,
    population: Population<X, L>, tape: Z, bit: bool,
) -> ArmCuts<X, L, S, Z, Q, V> {
    typed::ArmCuts {
        kernel: population.kernel,
        copies: population.copies,
        starts: |row: (w::Rows, X)| {
            let channels = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
            ((population.exterior)(row), Model {
                channels,
                cursor: chunks::Cursor { state: m::initial(game.initial, channels.len()), remaining: game.fuel },
            }, tape)
        },
        guides: |_: (w::Rows, X)| guide(game),
    }
}

pub open spec fn covered<N: noise::Primitives, X, L, S, Z, Q, V>(
    game: typed::Experiment<S, Z, aux::Action<Q>, aux::Public<V>, aux::Private>,
    arm: Arm<L, S, Z, Q, V>, population: Population<X, L>, tape: Z, bit: bool,
) -> bool {
    let base = pop::rows(hybrid::laws(game.roster));
    let rows = raw::paired(base, population.kernel);
    let map = cuts::<N, _, _, _, _, _, _>(game, population, tape, bit).starts;
    &&& raw::balanced(base, population.kernel, population.copies)
    &&& arm.starts == rate::starts(rows, map)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> ({
        let r = rate::setup(rows[i], map);
        &&& det::agrees(arm.system.right, guide(game).next, game.policy, tape,
            r.right, arm.history, arm.width, arm.depth)
        &&& schedule(game, tape, r.right, arm.history, arm.depth)
    })
}

pub proof fn covered_cuts<N: noise::Primitives, X, L, S, Z, Q, V>(
    game: typed::Experiment<S, Z, aux::Action<Q>, aux::Public<V>, aux::Private>,
    arm: Arm<L, S, Z, Q, V>, population: Population<X, L>, tape: Z, bit: bool,
)
    requires covered::<N, _, _, _, _, _, _>(game, arm, population, tape, bit),
    ensures typed::covered::<N, _, _, _, _, _, _, _, _>(
        game, arm, cuts::<N, _, _, _, _, _, _>(game, population, tape, bit), bit),
{
    let roster_rows = raw::paired(pop::rows(hybrid::laws(game.roster)), population.kernel);
    let proof_cuts = cuts::<N, _, _, _, _, _, _>(game, population, tape, bit);
    assert forall|i: int| 0 <= i < roster_rows.len() && (#[trigger] roster_rows[i]).1 > 0 implies ({
        let row = roster_rows[i].0;
        let r = rate::setup(roster_rows[i], proof_cuts.starts);
        let g = (proof_cuts.guides)(row);
        let cs = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        &&& (g.cursor)(r.right) == (chunks::Cursor {
            state: m::initial(game.initial, cs.len()), remaining: game.fuel,
        })
        &&& det::agrees(arm.system.right, g.next, game.policy, r.tape,
            r.right, arm.history, arm.width, arm.depth)
        &&& typed::journal_cuts(game, g, cs, r.tape, r.right, arm.history, arm.depth)
    }) by {
        let r = rate::setup(roster_rows[i], proof_cuts.starts);
        scheduled_cuts(game, tape, r.right, arm.history, arm.depth);
    }
}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>, work: session::Work<Z, Q, V>,
    pace: Option<held::Pace<Z, Q, V>>, roster: hybrid::Roster,
    initial: State<B, C, G, K, Q, V>, fuel: nat,
    real_arm: Arm<L, State<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_arm: Arm<R, State<B, C, G, K, Q, V>, Z, Q, V>,
    real_population: Population<X, L>, ideal_population: Population<Y, R>,
    real_reserve: Reserve<L, State<B, C, G, K, Q, V>, Q, V>,
    ideal_reserve: Reserve<R, State<B, C, G, K, Q, V>, Q, V>,
    precision: nat, caps: Seq<nat>,
)
    requires branch::arm_certificate(real_arm, real_reserve, p.policy, p.test),
        branch::arm_certificate(ideal_arm, ideal_reserve, p.policy, p.test),
        covered::<N, _, _, _, _, _, _>(experiment::<D, _, _, _, _, _, _, _, _>(
            p, work, pace, roster, initial, fuel), real_arm, real_population, p.tape, true),
        covered::<N, _, _, _, _, _, _>(experiment::<D, _, _, _, _, _, _, _, _>(
            p, work, pace, roster, initial, fuel), ideal_arm, ideal_population, p.tape, false),
        precision > 0, support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(roster, seq![],
            session::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace), initial, fuel, precision, caps),
    ensures ({
        let z = session::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace);
        let packet = rate::packet::<N, _>(roster, z, initial, fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, p.policy, p.test);
        let b = branch::counts(ideal_arm, ideal_reserve, p.policy, p.test);
        &&& combined::compatible(a, b, packet)
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
    }),
{
    let game = experiment::<D, _, _, _, _, _, _, _, _>(p, work, pace, roster, initial, fuel);
    covered_cuts::<N, _, _, _, _, _, _>(game, real_arm, real_population, p.tape, true);
    covered_cuts::<N, _, _, _, _, _, _>(game, ideal_arm, ideal_population, p.tape, false);
    typed::application::<N, _, _, _, _, _, _, _, _, _, _, _>(
        game, real_arm, ideal_arm,
        cuts::<N, _, _, _, _, _, _>(game, real_population, p.tape, true),
        cuts::<N, _, _, _, _, _, _>(game, ideal_population, p.tape, false),
        real_reserve, ideal_reserve, precision, caps);
}

}
