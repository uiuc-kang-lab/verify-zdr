//! Reinstall the typed raw choice at each fresh scored packet boundary.
use crate::{auxiliary as aux, causal, envelope as host, feed, held, hybrid,
    machine as m, mixed, ordinary, packet_chunks as chunks, raw_history as h, scored};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, traffic, two};
use vstd::prelude::*;

verus! {

pub type Work<Seed, Q, V> = spec_fn(Seed, aux::View<Q, V>, causal::Action) -> mixed::Trace;

pub open spec fn setup_at<P: Primitives, B, C, G, K, Q, V, Seed>(
    p: scored::Setup<P, B, C, G, K, Q, V, Seed>, work: Work<Seed, Q, V>,
    s: scored::State<B, C, G, K, Q, V>,
) -> Option<scored::Setup<P, B, C, G, K, Q, V, Seed>> {
    if s.held.is_some() || s.broken {
        Some(p)
    } else {
        match feed::selected(p.policy, p.tape, s.history) {
            Some(action) if feed::eligible(p.raw, s.raw, action) => Some(feed::for_scored(
                p, s.raw.history, action, work(p.tape, host::host_view(s.history), action),
            )),
            Some(_) => None,
            None => Some(p),
        }
    }
}

pub open spec fn pace_at<B, C, G, K, Q, V, Seed>(
    pace: Option<held::Pace<Seed, Q, V>>, tape: Seed, s: scored::State<B, C, G, K, Q, V>,
) -> held::Decision<Q> {
    match pace {
        Some(pacing) => held::decision(pacing, tape, s),
        None => held::Decision::Resume,
    }
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    p: scored::Setup<P, B, C, G, K, Q, V, Seed>, work: Work<Seed, Q, V>,
    pace: Option<held::Pace<Seed, Q, V>>,
) -> m::Driver<scored::State<B, C, G, K, Q, V>> {
    let base = scored::driver::<D, _, _, _, _, _, _, _, _>(p);
    m::Driver {
        choose: |s| match setup_at(p, work, s) {
            Some(setup) => held::command(setup, s, pace_at(pace, p.tape, s)),
            None => None,
        },
        receive: |s, event| match setup_at(p, work, s) {
            Some(setup) => held::receive::<D, _, _, _, _, _, _, _, _>(setup, s, pace_at(pace, p.tape, s), event),
            None => s,
        },
        vote: base.vote,
    }
}

pub proof fn fresh_packet<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: scored::Setup<P, B, C, G, K, Q, V, Seed>, work: Work<Seed, Q, V>,
    pace: Option<held::Pace<Seed, Q, V>>, s: m::State<scored::State<B, C, G, K, Q, V>>,
    action: causal::Action,
)
    requires s.local.held.is_none(), !s.local.broken,
        feed::selected(p.policy, p.tape, s.local.history) == Some(action), feed::eligible(p.raw, s.local.raw, action),
    ensures ({
        let priced = work(p.tape, host::host_view(s.local.history), action);
        let fed = feed::for_scored(p, s.local.raw.history, action, priced);
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace);
        let raw = ordinary::driver::<D, _, _, _, _>(fed.raw);
        let cmd = ordinary::command(fed.raw, s.local.raw).unwrap();
        let after = m::step(channels, z, s, cmd);
        &&& setup_at(p, work, s.local) == Some(fed)
        &&& causal::selected(fed.raw, s.local.raw) == Some(action)
        &&& (z.choose)(s.local) == Some(cmd)
        &&& scored::project(after) == m::step(channels, raw, scored::project(s), cmd)
        &&& after.local.packet_steps == s.local.packet_steps + 1
        &&& after.local.auxiliary == s.local.auxiliary
    }),
{
    let priced = work(p.tape, host::host_view(s.local.history), action);
    let fed = feed::for_scored(p, s.local.raw.history, action, priced);
    feed::scored_step::<D, _, _, _, _, _, _, _, _>(channels, p, s, action, priced);
    let cmd = ordinary::command(fed.raw, s.local.raw).unwrap();
    scored::packet_step::<D, _, _, _, _, _, _, _, _>(channels, fed, s, action, cmd);
    match cmd {
        m::Command::Launch(_) => {},
        m::Command::Submit(..) => {},
        m::Command::Local => {},
    }
}

pub proof fn unavailable_packet_stops<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: scored::Setup<P, B, C, G, K, Q, V, Seed>, work: Work<Seed, Q, V>,
    pace: Option<held::Pace<Seed, Q, V>>, s: m::State<scored::State<B, C, G, K, Q, V>>,
    action: causal::Action, fuel: nat,
)
    requires s.local.held.is_none(), !s.local.broken,
        feed::selected(p.policy, p.tape, s.local.history) == Some(action), !feed::eligible(p.raw, s.local.raw, action),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace);
        &&& (z.choose)(s.local).is_none()
        &&& m::run(channels, z, s, fuel) == s.local
    }),
{
    reveal_with_fuel(m::run, 1);
}

pub proof fn reached_packet<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: scored::Setup<P, B, C, G, K, Q, V, Seed>, work: Work<Seed, Q, V>,
    pace: Option<held::Pace<Seed, Q, V>>, start: chunks::Cursor<scored::State<B, C, G, K, Q, V>>,
    prefix: nat, action: causal::Action,
)
    requires ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace);
        let reached = chunks::advance(channels, z, start, prefix);
        let s = reached.state.local;
        &&& reached.remaining > 0 && s.held.is_none() && !s.broken
        &&& feed::selected(p.policy, p.tape, s.history) == Some(action)
        &&& feed::eligible(p.raw, s.raw, action)
    }),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace);
        let reached = chunks::advance(channels, z, start, prefix);
        let next = chunks::advance(channels, z, reached, 1);
        let s = reached.state.local;
        let fed = feed::for_scored(p, s.raw.history, action, work(p.tape, host::host_view(s.history), action));
        let cmd = ordinary::command(fed.raw, s.raw).unwrap();
        let raw = ordinary::driver::<D, _, _, _, _>(fed.raw);
        &&& next.remaining + 1 == reached.remaining
        &&& scored::project(next.state) == m::step(channels, raw, scored::project(reached.state), cmd)
        &&& next.state.local.packet_steps == s.packet_steps + 1
    }),
{
    let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace);
    let reached = chunks::advance(channels, z, start, prefix);
    fresh_packet::<D, _, _, _, _, _, _, _, _>(channels, p, work, pace, reached.state, action);
    reveal_with_fuel(chunks::advance, 2);
}

pub proof fn base_step<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: scored::Setup<P, B, C, G, K, Q, V, Seed>, work: Work<Seed, Q, V>,
    pace: Option<held::Pace<Seed, Q, V>>, s: m::State<scored::State<B, C, G, K, Q, V>>,
    cmd: m::Command,
)
    requires s.local.held.is_some() || feed::selected(p.policy, p.tape, s.local.history).is_none(),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace);
        let previous = match pace {
            Some(pacing) => held::driver::<D, _, _, _, _, _, _, _, _>(p, pacing),
            None => scored::driver::<D, _, _, _, _, _, _, _, _>(p),
        };
        &&& setup_at(p, work, s.local) == Some(p)
        &&& (z.choose)(s.local) == (previous.choose)(s.local)
        &&& m::step(channels, z, s, cmd) == m::step(channels, previous, s, cmd)
        &&& z.vote == previous.vote
    }),
{
    match cmd {
        m::Command::Launch(_) => {},
        m::Command::Submit(..) => {},
        m::Command::Local => {},
    }
}

pub proof fn resume_held_turn<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: scored::Setup<P, B, C, G, K, Q, V, Seed>, work: Work<Seed, Q, V>,
    pace: Option<held::Pace<Seed, Q, V>>, s: m::State<scored::State<B, C, G, K, Q, V>>,
    turn: ordinary::Turn,
)
    requires s.local.held == Some(causal::Action { signal: turn.signal, choice: h::Choice::Original(turn.act) }),
        s.local.raw.held == Some(turn), !s.local.broken,
        s.local.raw.problem.is_none(), s.local.raw.tape.len() > 0,
        pace_at(pace, p.tape, s.local) == held::Decision::Resume,
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace);
        let raw = ordinary::driver::<D, _, _, _, _>(p.raw);
        let cmd = ordinary::command(p.raw, s.local.raw).unwrap();
        &&& setup_at(p, work, s.local) == Some(p)
        &&& ordinary::choice(p.raw, s.local.raw) == Some((turn.input, turn.signal, h::Choice::Original(turn.act)))
        &&& (z.choose)(s.local) == Some(cmd)
        &&& scored::project(m::step(channels, z, s, cmd))
            == m::step(channels, raw, scored::project(s), cmd)
    }),
{
    let cmd = ordinary::command(p.raw, s.local.raw).unwrap();
    let action = causal::Action { signal: turn.signal, choice: h::Choice::Original(turn.act) };
    scored::packet_step::<D, _, _, _, _, _, _, _, _>(channels, p, s, action, cmd);
    base_step::<D, _, _, _, _, _, _, _, _>(channels, p, work, pace, s, cmd);
    if let Some(pacing) = pace {
        held::resume_is_original::<D, _, _, _, _, _, _, _, _>(channels, p, pacing, s, cmd);
    }
}

pub proof fn session_fee<N: noise::Primitives, D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    roster: hybrid::Roster, p: scored::Setup<P, B, C, G, K, Q, V, Seed>, work: Work<Seed, Q, V>,
    pace: Option<held::Pace<Seed, Q, V>>, initial: scored::State<B, C, G, K, Q, V>, fuel: nat,
    precision: nat, caps: Seq<nat>,
)
    requires two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(roster, seq![], driver::<D, _, _, _, _, _, _, _, _>(p, work, pace),
            initial, fuel, precision, caps),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace);
        let left = hybrid::score::<N, _>(roster, seq![], z, initial, fuel, true);
        let right = hybrid::score::<N, _>(roster, seq![], z, initial, fuel, false);
        traffic::dist(precision * left, precision * right) <=
            hybrid::sensitive::charges::<N, _>(roster, z, initial, fuel, precision, caps)(seq![])
    }),
{
    let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace);
    hybrid::sensitive::telescope::<N, _>(roster, seq![], z, initial, fuel, precision, caps);
}

} // verus!
