//! Pacing at public cuts while the original scored driver holds a packet action.
use crate::{auxiliary as aux, causal, envelope as host, machine as m, scored};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub enum Decision<Q> { Resume, Observe(Q), Stop }

pub type Pace<Seed, Q, V> = spec_fn(Seed, causal::Action, aux::View<Q, V>) -> Decision<Q>;

pub open spec fn decision<B, C, G, K, Q, V, Seed>(
    pace: Pace<Seed, Q, V>, tape: Seed, s: scored::State<B, C, G, K, Q, V>,
) -> Decision<Q> {
    match s.held {
        Some(action) if !s.broken => pace(tape, action, host::host_view(s.history)),
        _ => Decision::Resume,
    }
}

pub open spec fn command<P: Primitives, B, C, G, K, Q, V, Seed>(
    p: scored::Setup<P, B, C, G, K, Q, V, Seed>, s: scored::State<B, C, G, K, Q, V>,
    d: Decision<Q>,
) -> Option<m::Command> {
    match d {
        Decision::Resume => scored::command(scored::selected(p, s)),
        Decision::Observe(q) => if (p.authority)(s.auxiliary, host::host_view(s.history), q).is_some() {
            Some(m::Command::Local)
        } else { None },
        Decision::Stop => None,
    }
}

pub open spec fn receive<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    p: scored::Setup<P, B, C, G, K, Q, V, Seed>, s: scored::State<B, C, G, K, Q, V>,
    d: Decision<Q>, event: m::Event,
) -> scored::State<B, C, G, K, Q, V> {
    match d {
        Decision::Resume => scored::receive::<D, _, _, _, _, _, _, _, _>(p, s, event),
        Decision::Observe(q) if event is Local =>
            match (p.authority)(s.auxiliary, host::host_view(s.history), q) {
                Some((state, value)) => scored::State {
                    auxiliary: state, history: s.history.push(scored::auxiliary_row(q, value)), ..s
                },
                None => s,
            },
        _ => s,
    }
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    p: scored::Setup<P, B, C, G, K, Q, V, Seed>, pace: Pace<Seed, Q, V>,
) -> m::Driver<scored::State<B, C, G, K, Q, V>> {
    let original = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
    m::Driver {
        choose: |s| command(p, s, decision(pace, p.tape, s)),
        receive: |s, event| receive::<D, _, _, _, _, _, _, _, _>(p, s, decision(pace, p.tape, s), event),
        vote: original.vote,
    }
}

pub proof fn public_decision<B, C, G, K, Q, V, Seed>(pace: Pace<Seed, Q, V>, tape: Seed,
    a: scored::State<B, C, G, K, Q, V>, b: scored::State<B, C, G, K, Q, V>,
)
    requires a.held == b.held, a.broken == b.broken,
        host::host_view(a.history) == host::host_view(b.history),
    ensures decision(pace, tape, a) == decision(pace, tape, b),
{
}

pub proof fn resume_is_original<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: scored::Setup<P, B, C, G, K, Q, V, Seed>, pace: Pace<Seed, Q, V>,
    s: m::State<scored::State<B, C, G, K, Q, V>>, cmd: m::Command,
)
    requires s.local.held.is_none() || decision(pace, p.tape, s.local) == Decision::Resume,
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, pace);
        let original = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
        &&& (z.choose)(s.local) == (original.choose)(s.local)
        &&& m::step(channels, z, s, cmd) == m::step(channels, original, s, cmd)
        &&& z.vote == original.vote
    }),
{
    match cmd {
        m::Command::Launch(_) => {},
        m::Command::Submit(..) => {},
        m::Command::Local => {},
    }
}

pub proof fn rejected_observation_stops<P: Primitives, B, C, G, K, Q, V, Seed>(
    p: scored::Setup<P, B, C, G, K, Q, V, Seed>, pace: Pace<Seed, Q, V>,
    s: scored::State<B, C, G, K, Q, V>, request: Q,
)
    requires decision(pace, p.tape, s) == Decision::Observe(request),
        (p.authority)(s.auxiliary, host::host_view(s.history), request).is_none(),
    ensures command(p, s, decision(pace, p.tape, s)).is_none(),
{
}

pub proof fn held_observation<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: scored::Setup<P, B, C, G, K, Q, V, Seed>, pace: Pace<Seed, Q, V>,
    s: m::State<scored::State<B, C, G, K, Q, V>>, request: Q, next: K, value: V,
)
    requires decision(pace, p.tape, s.local) == Decision::Observe(request),
        (p.authority)(s.local.auxiliary, host::host_view(s.local.history), request) == Some((next, value)),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, pace);
        let after = m::step(channels, z, s, m::Command::Local);
        let row = scored::auxiliary_row(request, value);
        let original = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
        &&& s.local.held.is_some()
        &&& (z.choose)(s.local) == Some(m::Command::Local)
        &&& scored::project(after) == scored::project(s)
        &&& after.local.packet_steps == s.local.packet_steps
        &&& after.local.held == s.local.held
        &&& (original.choose)(after.local) == (original.choose)(s.local)
        &&& after.local.auxiliary == next
        &&& after.local.history == s.local.history.push(row)
        &&& row.reply.environment == Seq::empty()
        &&& aux::project(after.local.history) == aux::project(s.local.history)
    }),
{
    let history = s.local.history;
    assert(history.push(scored::auxiliary_row(request, value)).drop_last() =~= history);
}

pub proof fn held_stop<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: scored::Setup<P, B, C, G, K, Q, V, Seed>, pace: Pace<Seed, Q, V>,
    s: m::State<scored::State<B, C, G, K, Q, V>>, fuel: nat,
)
    requires decision(pace, p.tape, s.local) == Decision::Stop,
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, pace);
        let stopped = m::run(channels, z, s, fuel);
        &&& s.local.held.is_some()
        &&& (z.choose)(s.local).is_none()
        &&& stopped == s.local
        &&& (z.vote)(stopped) == (p.test)(p.tape, s.local.history)
    }),
{
    reveal_with_fuel(m::run, 1);
}

pub proof fn stop_after_held_observation<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: scored::Setup<P, B, C, G, K, Q, V, Seed>, pace: Pace<Seed, Q, V>,
    s: m::State<scored::State<B, C, G, K, Q, V>>, request: Q, next: K, value: V, fuel: nat,
)
    requires decision(pace, p.tape, s.local) == Decision::Observe(request),
        (p.authority)(s.local.auxiliary, host::host_view(s.local.history), request) == Some((next, value)),
        fuel > 0,
        ({
            let z = driver::<D, _, _, _, _, _, _, _, _>(p, pace);
            let after = m::step(channels, z, s, m::Command::Local);
            fuel == 1 || decision(pace, p.tape, after.local) == Decision::Stop
        }),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, pace);
        let stopped = m::run(channels, z, s, fuel);
        let full = s.local.history.push(scored::auxiliary_row(request, value));
        &&& stopped.raw == s.local.raw
        &&& stopped.held == s.local.held
        &&& stopped.history == full
        &&& (z.vote)(stopped) == (p.test)(p.tape, full)
    }),
{
    let z = driver::<D, _, _, _, _, _, _, _, _>(p, pace);
    let after = m::step(channels, z, s, m::Command::Local);
    held_observation::<D, _, _, _, _, _, _, _, _>(channels, p, pace, s, request, next, value);
    if fuel > 1 {
        held_stop::<D, _, _, _, _, _, _, _, _>(channels, p, pace, after, (fuel - 1) as nat);
    }
    reveal_with_fuel(m::run, 2);
    assert(m::run(channels, z, s, fuel) == after.local);
}

} // verus!
