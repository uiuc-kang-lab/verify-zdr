//! Weighted exterior branch bound for the actual auxiliary-scored packet driver.
use crate::{
    auxiliary as aux, branch, causal, deterministic as det, envelope as host,
    host_composition as combined, hybrid, machine as m, packet_chunks as chunks,
    population as pop, raw_application as raw, scored,
};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, traffic, two, workers as w};
use vstd::prelude::*;

verus! {

pub type Body<B, C, G, K, Q, V> = scored::State<B, C, G, K, Q, V>;
pub type Cursor<B, C, G, K, Q, V> = chunks::Cursor<Body<B, C, G, K, Q, V>>;

pub struct Model<B, C, G, K, Q, V> {
    pub channels: Seq<m::Channel>,
    pub cursor: Cursor<B, C, G, K, Q, V>,
}

pub struct Cut<B, C, G, K, Q, V> {
    pub cursor: Cursor<B, C, G, K, Q, V>,
    pub steps: nat,
    pub row: Option<aux::Round<Q, V>>,
}

pub type Arm<L, Z, B, C, G, K, Q, V> =
    combined::Arm<L, Model<B, C, G, K, Q, V>, Z, aux::Action<Q>, aux::Public<V>, aux::Private>;
pub type Reserve<L, B, C, G, K, Q, V> =
    branch::Reserve<L, Model<B, C, G, K, Q, V>, aux::Round<Q, V>>;

#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(Z)]
pub struct Game<P: Primitives, B, C, G, K, Q, V, Z> {
    pub setup: scored::Setup<P, B, C, G, K, Q, V, Z>,
    pub roster: hybrid::Roster,
    pub initial: Body<B, C, G, K, Q, V>,
    pub fuel: nat,
}

#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(L)]
pub struct Population<X, L> {
    pub kernel: raw::Kernel<X>,
    pub exterior: spec_fn((w::Rows, X)) -> L,
    pub copies: nat,
}

pub open spec fn selected<P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>, s: Body<B, C, G, K, Q, V>,
) -> Option<aux::Action<Q>> {
    match scored::selected(p, s) {
        Some(scored::Selected::Auxiliary(q, _, _)) => Some(aux::Action::Auxiliary(q)),
        Some(scored::Selected::Packet(a, _)) => Some(aux::Action::Packet(a)),
        None => None,
    }
}

pub open spec fn journal<B, C, G, K, Q, V>(s: Body<B, C, G, K, Q, V>) -> bool {
    causal::external_history(aux::project(s.history)) == causal::packet_history(s.raw.history)
}

proof fn selected_command<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>, s: Body<B, C, G, K, Q, V>,
)
    ensures selected(p, s).is_some() == (scored::driver::<D, _, _, _, _, _, _, _, _>(p).choose)(s).is_some(),
{}

proof fn step_journal<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>, channels: Seq<m::Channel>,
    before: m::State<Body<B, C, G, K, Q, V>>, cmd: m::Command,
)
    requires journal(before.local),
        (scored::driver::<D, _, _, _, _, _, _, _, _>(p).choose)(before.local) == Some(cmd),
        !m::step(channels, scored::driver::<D, _, _, _, _, _, _, _, _>(p), before, cmd).local.broken,
    ensures journal(m::step(channels, scored::driver::<D, _, _, _, _, _, _, _, _>(p), before, cmd).local),
{
    let driver = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
    let after = m::step(channels, driver, before, cmd);
    match scored::selected(p, before.local) {
        Some(scored::Selected::Auxiliary(q, k, value)) => {
            assert(cmd == m::Command::Local);
            scored::auxiliary_step::<D, _, _, _, _, _, _, _, _>(channels, p, before, q, k, value);
        },
        Some(scored::Selected::Packet(a, picked)) => {
            assert(cmd == picked);
            let event = match cmd {
                m::Command::Launch(i) if i < channels.len() && i < before.phases.len()
                    && before.phases[i as int] is Waiting => {
                    let c = channels[i as int].state;
                    m::Event::Launched(i, c.history, c.keys.is_some())
                },
                m::Command::Submit(i, d, op) if i < channels.len() && i < before.phases.len()
                    && m::ready(before.phases[i as int], d) =>
                    m::Event::Sent(i, d, m::seal(channels[i as int], d, op)),
                m::Command::Local => m::Event::Local,
                _ => m::Event::Denied,
            };
            assert(after.local == (driver.receive)(before.local, event));
            let raw = crate::ordinary::take::<D, _, _, _, _>(p.raw, before.local.raw, event);
            assert(after.local == scored::record_packet(before.local, a, raw));
            assert(raw.history == before.local.raw.history
                || causal::appended(before.local.raw.history, raw.history, a.signal).is_some());
            scored::packet_journal(before.local, a, raw);
        },
        None => {},
    }
}

proof fn first_step<S>(channels: Seq<m::Channel>, driver: m::Driver<S>, at: chunks::Cursor<S>, k: nat)
    requires at.remaining > 0, (driver.choose)(at.state.local).is_some(),
    ensures ({
        let after = chunks::advance(channels, driver, at, 1);
        &&& after.remaining + 1 == at.remaining
        &&& after.state == m::step(channels, driver, at.state, (driver.choose)(at.state.local).unwrap())
        &&& chunks::advance(channels, driver, at, 1 + k) == chunks::advance(channels, driver, after, k)
    }),
{
    reveal_with_fuel(chunks::advance, 2);
}

pub open spec fn follow<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>, channels: Seq<m::Channel>,
    at: Cursor<B, C, G, K, Q, V>, action: aux::Action<Q>,
) -> Cut<B, C, G, K, Q, V>
    decreases at.remaining,
{
    if at.remaining == 0 || selected(p, at.state.local) != Some(action) {
        Cut { cursor: at, steps: 0, row: None }
    } else {
        let driver = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
        let after = chunks::advance(channels, driver, at, 1);
        let old = at.state.local.history;
        let seen = after.state.local.history;
        if after.remaining >= at.remaining {
            Cut { cursor: at, steps: 0, row: None }
        } else if after.state.local.broken {
            Cut { cursor: after, steps: 1, row: None }
        } else if seen == old {
            let rest = follow::<D, _, _, _, _, _, _, _, _>(p, channels, after, action);
            Cut { steps: 1 + rest.steps, ..rest }
        } else {
            let row = seen.last();
            Cut { cursor: after, steps: 1,
                row: if seen == old.push(row) && row.action == action { Some(row) } else { None },
            }
        }
    }
}

pub proof fn reached<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>, channels: Seq<m::Channel>,
    at: Cursor<B, C, G, K, Q, V>, action: aux::Action<Q>,
)
    requires journal(at.state.local),
    ensures ({
        let driver = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
        let cut = follow::<D, _, _, _, _, _, _, _, _>(p, channels, at, action);
        &&& cut.cursor == chunks::advance(channels, driver, at, cut.steps)
        &&& cut.cursor.remaining + cut.steps == at.remaining
        &&& cut.row matches Some(row) ==> cut.steps > 0
            && cut.cursor.state.local.history == at.state.local.history.push(row)
            && row.action == action && journal(cut.cursor.state.local)
    }),
    decreases at.remaining,
{
    let driver = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
    if at.remaining > 0 && selected(p, at.state.local) == Some(action) {
        selected_command::<D, _, _, _, _, _, _, _, _>(p, at.state.local);
        first_step(channels, driver, at, 0);
        let after = chunks::advance(channels, driver, at, 1);
        if !after.state.local.broken {
            step_journal::<D, _, _, _, _, _, _, _, _>(p, channels, at.state,
                (driver.choose)(at.state.local).unwrap());
            if after.state.local.history == at.state.local.history {
                reached::<D, _, _, _, _, _, _, _, _>(p, channels, after, action);
                let rest = follow::<D, _, _, _, _, _, _, _, _>(p, channels, after, action);
                first_step(channels, driver, at, rest.steps);
            }
        }
    }
}

pub open spec fn next<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>,
) -> det::Next<Model<B, C, G, K, Q, V>, aux::Action<Q>, aux::Public<V>, aux::Private> {
    |s: Model<B, C, G, K, Q, V>, _, action| {
        let cut = follow::<D, _, _, _, _, _, _, _, _>(p, s.channels, s.cursor, action);
        let successor = Model { cursor: cut.cursor, ..s };
        let reply = match cut.row {
            Some(row) => row.reply,
            None => host::Reply { host: aux::Public::Unavailable, environment: seq![] },
        };
        (successor, reply)
    }
}

pub open spec fn guide<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>,
) -> chunks::Guide<Body<B, C, G, K, Q, V>, Model<B, C, G, K, Q, V>,
    aux::Action<Q>, aux::Public<V>, aux::Private>
{
    chunks::Guide {
        cursor: |s: Model<B, C, G, K, Q, V>| s.cursor,
        steps: |s: Model<B, C, G, K, Q, V>, _, action|
            follow::<D, _, _, _, _, _, _, _, _>(p, s.channels, s.cursor, action).steps,
        next: next::<D, _, _, _, _, _, _, _, _>(p),
    }
}

pub open spec fn scheduled<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>,
    s: Model<B, C, G, K, Q, V>, history: aux::History<Q, V>, depth: nat,
) -> bool
    decreases depth,
{
    let at = s.cursor;
    let driver = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
    let action = host::host_action(p.policy, p.tape, history);
    &&& at.state.local.history == history
    &&& journal(at.state.local)
    &&& if depth == 0 || action.is_none() {
        at.remaining == 0 || (driver.choose)(at.state.local).is_none()
    } else {
        let a = action.unwrap();
        let cut = follow::<D, _, _, _, _, _, _, _, _>(p, s.channels, at, a);
        let step = next::<D, _, _, _, _, _, _, _, _>(p)(s, history, a);
        &&& cut.row.is_some()
        &&& scheduled::<D, _, _, _, _, _, _, _, _>(p, step.0,
            history.push(host::Round { action: a, reply: step.1 }), (depth - 1) as nat)
    }
}

pub proof fn exact_cuts<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: scored::Setup<P, B, C, G, K, Q, V, Z>,
    s: Model<B, C, G, K, Q, V>, history: aux::History<Q, V>, depth: nat,
)
    requires scheduled::<D, _, _, _, _, _, _, _, _>(p, s, history, depth),
    ensures chunks::conforms(guide::<D, _, _, _, _, _, _, _, _>(p), s.channels,
        scored::driver::<D, _, _, _, _, _, _, _, _>(p), p.policy, p.tape, p.test, s, history, depth),
    decreases depth,
{
    if depth > 0 {
        if let Some(action) = host::host_action(p.policy, p.tape, history) {
            let step = next::<D, _, _, _, _, _, _, _, _>(p)(s, history, action);
            let cut = follow::<D, _, _, _, _, _, _, _, _>(p, s.channels, s.cursor, action);
            reached::<D, _, _, _, _, _, _, _, _>(p, s.channels, s.cursor, action);
            assert(selected(p, s.cursor.state.local) == Some(action));
            selected_command::<D, _, _, _, _, _, _, _, _>(p, s.cursor.state.local);
            assert(cut.row.unwrap() == (host::Round { action, reply: step.1 }));
            exact_cuts::<D, _, _, _, _, _, _, _, _>(p, step.0,
                history.push(host::Round { action, reply: step.1 }), (depth - 1) as nat);
        }
    }
}

pub open spec fn map_start<N: noise::Primitives, P: Primitives, L, X, B, C, G, K, Q, V, Z>(
    game: Game<P, B, C, G, K, Q, V, Z>, population: Population<X, L>, bit: bool,
) -> rate::MapStart<(w::Rows, X), L, Model<B, C, G, K, Q, V>, Z> {
    |row: (w::Rows, X)| {
        let channels = hybrid::channels::<N>(game.roster, row.0, bit) + seq![];
        ((population.exterior)(row), Model {
            channels,
            cursor: chunks::Cursor { state: m::initial(game.initial, channels.len()), remaining: game.fuel },
        }, game.setup.tape)
    }
}

pub open spec fn covered<N: noise::Primitives, D: Hash, P: Primitives, L, X, B, C, G, K, Q, V, Z>(
    game: Game<P, B, C, G, K, Q, V, Z>, population: Population<X, L>, bit: bool,
    arm: Arm<L, Z, B, C, G, K, Q, V>,
) -> bool {
    let base = pop::rows(hybrid::laws(game.roster));
    let rows = raw::paired(base, population.kernel);
    let map = map_start::<N, _, _, _, _, _, _, _, _, _, _>(game, population, bit);
    &&& raw::balanced(base, population.kernel, population.copies)
    &&& arm.starts == rate::starts(rows, map)
    &&& arm.system.right == det::repeated(next::<D, _, _, _, _, _, _, _, _>(game.setup), arm.width)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> ({
        let r = rate::setup(rows[i], map);
        scheduled::<D, _, _, _, _, _, _, _, _>(game.setup, r.right, arm.history, arm.depth)
    })
}

pub proof fn roster_rate<N: noise::Primitives, D: Hash, P: Primitives, L, X, B, C, G, K, Q, V, Z>(
    game: Game<P, B, C, G, K, Q, V, Z>, population: Population<X, L>, bit: bool,
    arm: Arm<L, Z, B, C, G, K, Q, V>,
)
    requires covered::<N, D, _, _, _, _, _, _, _, _, _, _>(game, population, bit, arm),
    ensures ({
        let p = game.setup;
        let c = combined::counts(arm, p.policy, p.test);
        let score = hybrid::score::<N, _>(game.roster, seq![],
            scored::driver::<D, _, _, _, _, _, _, _, _>(p), game.initial, game.fuel, bit);
        c.modeled * support::mass(hybrid::laws(game.roster)) == score * c.total
    }),
{
    let p = game.setup;
    let driver = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
    let rows = raw::paired(pop::rows(hybrid::laws(game.roster)), population.kernel);
    let map = map_start::<N, _, _, _, _, _, _, _, _, _, _>(game, population, bit);
    let guides = |_: (w::Rows, X)| guide::<D, _, _, _, _, _, _, _, _>(p);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let r = rate::setup(rows[i], map);
        let g = guides(rows[i].0);
        let cs = hybrid::channels::<N>(game.roster, rows[i].0.0, bit) + seq![];
        &&& (g.cursor)(r.right) == (chunks::Cursor {
            state: m::initial(game.initial, cs.len()), remaining: game.fuel,
        })
        &&& det::agrees(arm.system.right, g.next, p.policy, r.tape, r.right, arm.history, arm.width, arm.depth)
        &&& chunks::conforms(g, cs, driver, p.policy, r.tape, p.test, r.right, arm.history, arm.depth)
    }) by {
        let r = rate::setup(rows[i], map);
        exact_cuts::<D, _, _, _, _, _, _, _, _>(p, r.right, arm.history, arm.depth);
        det::repeat_agrees(next::<D, _, _, _, _, _, _, _, _>(p), p.policy, r.tape,
            r.right, arm.history, arm.width, arm.depth);
    }
    rate::realizes_from_cuts::<N, _, _, _, _, _, _, _, _>(
        arm, population.kernel, map, population.copies, guides, p.policy, p.test,
        game.roster, driver, game.initial, game.fuel, bit);
    rate::rate::<N, _, _, _, _, _, _, _, _>(arm, population.kernel, map, population.copies,
        p.policy, p.test, game.roster, driver, game.initial, game.fuel, bit);
}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, B, C, G, K, Q, V, Z>(
    game: Game<P, B, C, G, K, Q, V, Z>, left: Population<X, L>, right: Population<Y, R>,
    real_arm: Arm<L, Z, B, C, G, K, Q, V>, ideal_arm: Arm<R, Z, B, C, G, K, Q, V>,
    real_reserve: Reserve<L, B, C, G, K, Q, V>, ideal_reserve: Reserve<R, B, C, G, K, Q, V>,
    precision: nat, caps: Seq<nat>,
)
    requires branch::arm_certificate(real_arm, real_reserve, game.setup.policy, game.setup.test),
        branch::arm_certificate(ideal_arm, ideal_reserve, game.setup.policy, game.setup.test),
        covered::<N, D, _, _, _, _, _, _, _, _, _, _>(game, left, true, real_arm),
        covered::<N, D, _, _, _, _, _, _, _, _, _, _>(game, right, false, ideal_arm),
        precision > 0, support::mass(hybrid::laws(game.roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(game.roster, seq![],
            scored::driver::<D, _, _, _, _, _, _, _, _>(game.setup), game.initial, game.fuel, precision, caps),
    ensures ({
        let p = game.setup;
        let driver = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
        let packet = rate::packet::<N, _>(game.roster, driver, game.initial, game.fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, p.policy, p.test);
        let b = branch::counts(ideal_arm, ideal_reserve, p.policy, p.test);
        &&& combined::compatible(a, b, packet)
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
    }),
{
    let p = game.setup;
    roster_rate::<N, D, _, _, _, _, _, _, _, _, _, _>(game, left, true, real_arm);
    roster_rate::<N, D, _, _, _, _, _, _, _, _, _, _>(game, right, false, ideal_arm);
    scored::scored_fee::<N, D, _, _, _, _, _, _, _, _>(
        game.roster, p, game.initial, game.fuel, precision, caps);
    let driver = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
    let packet = rate::packet::<N, _>(game.roster, driver, game.initial, game.fuel, precision, caps);
    assert(combined::distance(packet.precision * packet.ideal, packet.precision * packet.real)
        == traffic::dist(packet.precision * packet.real, packet.precision * packet.ideal));
    branch::application(real_arm, ideal_arm, real_reserve, ideal_reserve, p.policy, p.test, packet);
}

}
