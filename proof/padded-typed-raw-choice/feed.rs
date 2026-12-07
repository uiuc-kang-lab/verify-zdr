//! Feed one authorized typed host decision into the ordinary raw observer.
use crate::{auxiliary as aux, causal, envelope as host, joint, machine as m, mixed,
    ordinary, packet_chunks as chunks, raw_driver as raw, raw_history as h, scored};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub open spec fn selected<Seed, Q, V>(policy: aux::Policy<Seed, Q, V>, tape: Seed,
    history: aux::History<Q, V>,
) -> Option<causal::Action> {
    match host::host_action(policy, tape, history) {
        Some(aux::Action::Packet(action)) => Some(action),
        _ => None,
    }
}

pub proof fn same_public_choice<Seed, Q, V>(policy: aux::Policy<Seed, Q, V>, tape: Seed,
    a: aux::History<Q, V>, b: aux::History<Q, V>,
)
    requires host::host_view(a) == host::host_view(b),
    ensures selected(policy, tape, a) == selected(policy, tape, b),
{}

pub open spec fn key(history: h::Full) -> raw::Public {
    raw::public(joint::host_history(history))
}

pub open spec fn install<P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    where_: raw::Public, action: causal::Action, work: mixed::Trace,
) -> ordinary::Setup<P, B, C, G> {
    let old = p.observer;
    let observer = raw::Observer {
        host: |view, signal| if view == where_ && signal == action.signal {
            (action.choice, work)
        } else {
            (old.host)(view, signal)
        },
        ..old
    };
    ordinary::Setup { observer, ..p }
}

pub proof fn override_scope<P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    where_: raw::Public, action: causal::Action, work: mixed::Trace,
    view: raw::Public, signal: joint::Bytes,
)
    ensures ({
        let fed = install(p, where_, action, work);
        &&& fed.observer.env == p.observer.env
        &&& fed.observer.vote == p.observer.vote
        &&& fed.src == p.src && fed.geometry == p.geometry && fed.rejected_vote == p.rejected_vote
        &&& (fed.observer.host)(view, signal) == if view == where_ && signal == action.signal {
            (action.choice, work)
        } else {
            (p.observer.host)(view, signal)
        }
    }),
{}

pub open spec fn eligible<P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    s: ordinary::State<B, C, G>, action: causal::Action,
) -> bool {
    &&& s.held.is_none()
    &&& s.problem.is_none()
    &&& s.tape.len() > 0
    &&& (p.observer.env)(raw::full(s.history)).0 matches Some((_, signal)) && signal == action.signal
}

pub proof fn input_and_choice<P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    s: ordinary::State<B, C, G>, action: causal::Action, work: mixed::Trace,
)
    requires eligible(p, s, action),
    ensures ({
        let fed = install(p, key(s.history), action, work);
        let env = (p.observer.env)(raw::full(s.history));
        let input = env.0.unwrap().0;
        &&& h::turn(raw::lift(fed.observer), s.history).1 == env.1 + work
        &&& ordinary::choice(fed, s) == Some((input, action.signal, action.choice))
        &&& causal::selected(fed, s) == Some(action)
        &&& ordinary::vote(fed, s) == ordinary::vote(p, s)
    }),
{}

pub proof fn held_ignores_override<D: Hash, P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    s: ordinary::State<B, C, G>, where_: raw::Public, different: causal::Action,
    work: mixed::Trace, event: m::Event,
)
    requires s.held.is_some(),
    ensures ({
        let fed = install(p, where_, different, work);
        &&& ordinary::choice(fed, s) == ordinary::choice(p, s)
        &&& ordinary::command(fed, s) == ordinary::command(p, s)
        &&& ordinary::take::<D, _, _, _, _>(fed, s, event) == ordinary::take::<D, _, _, _, _>(p, s, event)
        &&& ordinary::vote(fed, s) == ordinary::vote(p, s)
    }),
{
    let fed = install(p, where_, different, work);
    if let Some((input, signal, h::Choice::Original(action))) = ordinary::choice(p, s) {
        let q = ordinary::Turn { input, signal, act: action };
        assert(ordinary::admissible(fed, s, q) == ordinary::admissible(p, s, q));
        assert(crate::dynamic::task(fed.src, s.src, input, signal, action)
            == crate::dynamic::task(p.src, s.src, input, signal, action));
    }
}

pub open spec fn cut<D: Hash, P: Primitives, B, C, G, Seed, Q, V>(p: ordinary::Setup<P, B, C, G>,
    policy: aux::Policy<Seed, Q, V>, tape: Seed, history: aux::History<Q, V>,
    channels: Seq<m::Channel>, at: causal::Cursor<B, C, G>, work: mixed::Trace,
) -> causal::Cut<B, C, G> {
    let s = at.state.local;
    match selected(policy, tape, history) {
        Some(action) if eligible(p, s, action) => causal::follow::<D, _, _, _, _>(channels,
            install(p, key(s.history), action, work), at, action),
        _ => causal::Cut { cursor: at, steps: 0, row: None },
    }
}

pub proof fn reached_cut<D: Hash, P: Primitives, B, C, G, Seed, Q, V>(p: ordinary::Setup<P, B, C, G>,
    policy: aux::Policy<Seed, Q, V>, tape: Seed, history: aux::History<Q, V>,
    channels: Seq<m::Channel>, at: causal::Cursor<B, C, G>, work: mixed::Trace, action: causal::Action,
)
    requires selected(policy, tape, history) == Some(action), eligible(p, at.state.local, action),
    ensures ({
        let fed = install(p, key(at.state.local.history), action, work);
        let drv = ordinary::driver::<D, _, _, _, _>(fed);
        let hit = cut::<D, _, _, _, _, _, _, _>(p, policy, tape, history, channels, at, work);
        &&& causal::selected(fed, at.state.local) == Some(action)
        &&& hit == causal::follow::<D, _, _, _, _>(channels, fed, at, action)
        &&& hit.cursor == chunks::advance(channels, drv, at, hit.steps)
        &&& hit.cursor.remaining + hit.steps == at.remaining
        &&& hit.row matches Some(row) ==> hit.steps > 0
            && hit.cursor.state.local.history == at.state.local.history.push(row)
            && row.signal == action.signal
        &&& forall|i: nat| i < hit.steps ==> ({
            let before = #[trigger] chunks::advance(channels, drv, at, i);
            before.state.local.history == at.state.local.history
                && causal::selected(fed, before.state.local) == Some(action)
        })
    }),
{
    input_and_choice(p, at.state.local, action, work);
    let fed = install(p, key(at.state.local.history), action, work);
    causal::reached::<D, _, _, _, _>(channels, fed, at, action);
}

pub proof fn refuses_unavailable_signal<D: Hash, P: Primitives, B, C, G, Seed, Q, V>(
    p: ordinary::Setup<P, B, C, G>, policy: aux::Policy<Seed, Q, V>, tape: Seed,
    history: aux::History<Q, V>, channels: Seq<m::Channel>, at: causal::Cursor<B, C, G>,
    work: mixed::Trace, action: causal::Action,
)
    requires selected(policy, tape, history) == Some(action), !eligible(p, at.state.local, action),
    ensures cut::<D, _, _, _, _, _, _, _>(p, policy, tape, history, channels, at, work)
        == (causal::Cut { cursor: at, steps: 0, row: None }),
{}

pub open spec fn for_scored<P: Primitives, B, C, G, K, Q, V, Seed>(
    p: scored::Setup<P, B, C, G, K, Q, V, Seed>, history: h::Full,
    action: causal::Action, work: mixed::Trace,
) -> scored::Setup<P, B, C, G, K, Q, V, Seed> {
    scored::Setup { raw: install(p.raw, key(history), action, work), ..p }
}

pub proof fn scored_step<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: scored::Setup<P, B, C, G, K, Q, V, Seed>,
    s: m::State<scored::State<B, C, G, K, Q, V>>, action: causal::Action, work: mixed::Trace,
)
    requires s.local.held.is_none(), !s.local.broken, eligible(p.raw, s.local.raw, action),
        selected(p.policy, p.tape, s.local.history) == Some(action),
    ensures ({
        let fed = for_scored(p, s.local.raw.history, action, work);
        let z = scored::driver::<D, _, _, _, _, _, _, _, _>(fed);
        let original = ordinary::driver::<D, _, _, _, _>(fed.raw);
        let cmd = ordinary::command(fed.raw, s.local.raw).unwrap();
        &&& scored::selected(fed, s.local) == Some(scored::Selected::Packet(action, cmd))
        &&& (z.choose)(s.local) == Some(cmd)
        &&& z.vote == scored::driver::<D, _, _, _, _, _, _, _, _>(p).vote
        &&& scored::project(m::step(channels, z, s, cmd))
            == m::step(channels, original, scored::project(s), cmd)
    }),
{
    input_and_choice(p.raw, s.local.raw, action, work);
    let fed = for_scored(p, s.local.raw.history, action, work);
    let cmd = ordinary::command(fed.raw, s.local.raw).unwrap();
    scored::packet_step::<D, _, _, _, _, _, _, _, _>(channels, fed, s, action, cmd);
}

} // verus!
