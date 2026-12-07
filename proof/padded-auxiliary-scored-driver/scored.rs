//! Authorized auxiliary observations in the actual scored roster machine.
use crate::{auxiliary as aux, causal, envelope as host, hybrid, machine as m, ordinary};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, traffic, two};
use vstd::prelude::*;

verus! {

pub struct State<B, C, G, K, Q, V> {
    pub raw: ordinary::State<B, C, G>,
    pub auxiliary: K,
    pub history: aux::History<Q, V>,
    pub held: Option<causal::Action>,
    pub packet_steps: nat,
    pub broken: bool,
}

#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(Seed)]
pub struct Setup<P: Primitives, B, C, G, K, Q, V, Seed> {
    pub raw: ordinary::Setup<P, B, C, G>,
    pub authority: aux::Authority<K, Q, V>,
    pub policy: aux::Policy<Seed, Q, V>,
    pub tape: Seed,
    pub test: aux::Test<Seed, Q, V>,
}

pub enum Selected<K, Q, V> {
    Auxiliary(Q, K, V),
    Packet(causal::Action, m::Command),
}

pub open spec fn selected<P: Primitives, B, C, G, K, Q, V, Seed>(
    p: Setup<P, B, C, G, K, Q, V, Seed>, s: State<B, C, G, K, Q, V>,
) -> Option<Selected<K, Q, V>> {
    if s.broken {
        None
    } else {
        let choice = match s.held {
            Some(a) => Some(aux::Action::Packet(a)),
            None => host::host_action(p.policy, p.tape, s.history),
        };
        match choice {
            Some(aux::Action::Auxiliary(q)) =>
                match (p.authority)(s.auxiliary, host::host_view(s.history), q) {
                    Some((state, value)) => Some(Selected::Auxiliary(q, state, value)),
                    None => None,
                },
            Some(aux::Action::Packet(a)) if causal::selected(p.raw, s.raw) == Some(a) =>
                match ordinary::command(p.raw, s.raw) {
                    Some(command) => Some(Selected::Packet(a, command)),
                    None => None,
                },
            _ => None,
        }
    }
}

pub open spec fn command<K, Q, V>(pick: Option<Selected<K, Q, V>>) -> Option<m::Command> {
    match pick {
        Some(Selected::Auxiliary(..)) => Some(m::Command::Local),
        Some(Selected::Packet(_, command)) => Some(command),
        None => None,
    }
}

pub open spec fn auxiliary_row<Q, V>(request: Q, value: V) -> aux::Round<Q, V> {
    host::Round {
        action: aux::Action::Auxiliary(request),
        reply: host::Reply { host: aux::Public::Auxiliary(value), environment: Seq::empty() },
    }
}

pub open spec fn packet_row<Q, V>(action: causal::Action, row: causal::Reply) -> aux::Round<Q, V> {
    host::Round {
        action: aux::Action::Packet(action),
        reply: host::Reply { host: aux::Public::Packet(row.host), environment: row.environment },
    }
}

pub open spec fn record_packet<B, C, G, K, Q, V>(s: State<B, C, G, K, Q, V>,
    a: causal::Action, raw: ordinary::State<B, C, G>) -> State<B, C, G, K, Q, V> {
    let reached = State { raw, packet_steps: s.packet_steps + 1, ..s };
    if raw.history == s.raw.history {
        State { held: Some(a), ..reached }
    } else {
        let row = causal::appended(s.raw.history, raw.history, a.signal);
        match row {
            Some(r) => State {
                held: None,
                history: s.history.push(packet_row(a, causal::reply(Some(r)))),
                ..reached
            },
            None => State { broken: true, ..reached },
        }
    }
}

pub open spec fn receive<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    p: Setup<P, B, C, G, K, Q, V, Seed>, s: State<B, C, G, K, Q, V>, event: m::Event,
) -> State<B, C, G, K, Q, V> {
    match selected(p, s) {
        Some(Selected::Auxiliary(request, state, value)) if event is Local => State {
            auxiliary: state, history: s.history.push(auxiliary_row(request, value)), ..s
        },
        Some(Selected::Packet(a, _)) =>
            record_packet(s, a, ordinary::take::<D, _, _, _, _>(p.raw, s.raw, event)),
        _ => s,
    }
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    p: Setup<P, B, C, G, K, Q, V, Seed>,
) -> m::Driver<State<B, C, G, K, Q, V>> {
    m::Driver {
        choose: |s| command(selected(p, s)),
        receive: |s, event| receive::<D, _, _, _, _, _, _, _, _>(p, s, event),
        vote: |s: State<B, C, G, K, Q, V>| (p.test)(p.tape, s.history),
    }
}

pub open spec fn project<B, C, G, K, Q, V>(
    s: m::State<State<B, C, G, K, Q, V>>,
) -> m::State<ordinary::State<B, C, G>> {
    m::State { local: s.local.raw, phases: s.phases }
}

pub proof fn auxiliary_step<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: Setup<P, B, C, G, K, Q, V, Seed>,
    s: m::State<State<B, C, G, K, Q, V>>, request: Q, next: K, value: V,
)
    requires selected(p, s.local) == Some(Selected::Auxiliary(request, next, value)),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p);
        let after = m::step(channels, z, s, m::Command::Local);
        let row = auxiliary_row(request, value);
        &&& (z.choose)(s.local) == Some(m::Command::Local)
        &&& project(after) == project(s)
        &&& after.local.packet_steps == s.local.packet_steps
        &&& after.local.auxiliary == next
        &&& after.local.history == s.local.history.push(row)
        &&& after.local.held == s.local.held
        &&& row.reply.environment == Seq::empty()
        &&& aux::project(after.local.history) == aux::project(s.local.history)
    }),
{
    let history = s.local.history;
    let out = history.push(auxiliary_row(request, value));
    assert(out.drop_last() =~= history);
}

pub proof fn packet_step<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: Setup<P, B, C, G, K, Q, V, Seed>,
    s: m::State<State<B, C, G, K, Q, V>>, action: causal::Action, picked: m::Command,
)
    requires selected(p, s.local) == Some(Selected::Packet(action, picked)),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p);
        let raw = ordinary::driver::<D, _, _, _, _>(p.raw);
        let after = m::step(channels, z, s, picked);
        &&& (z.choose)(s.local) == Some(picked)
        &&& (raw.choose)(s.local.raw) == Some(picked)
        &&& project(after) == m::step(channels, raw, project(s), picked)
        &&& after.local.auxiliary == s.local.auxiliary
        &&& after.local.packet_steps == s.local.packet_steps + 1
    }),
{
    match picked {
        m::Command::Launch(_) => {},
        m::Command::Submit(..) => {},
        m::Command::Local => {},
    }
}

pub proof fn packet_journal<B, C, G, K, Q, V>(s: State<B, C, G, K, Q, V>,
    action: causal::Action, raw: ordinary::State<B, C, G>)
    requires causal::external_history(aux::project(s.history)) == causal::packet_history(s.raw.history),
        raw.history == s.raw.history || causal::appended(s.raw.history, raw.history, action.signal).is_some(),
    ensures ({
        let n = record_packet(s, action, raw);
        &&& causal::external_history(aux::project(n.history)) == causal::packet_history(n.raw.history)
        &&& if raw.history == s.raw.history {
            n.history == s.history && n.held == Some(action)
        } else {
            n.held.is_none()
                && n.history == s.history.push(packet_row(action, causal::reply(causal::appended(
                    s.raw.history, raw.history, action.signal))))
        }
    }),
{
    if raw.history != s.raw.history {
        let row = causal::appended(s.raw.history, raw.history, action.signal).unwrap();
        let reply = causal::reply(Some(row));
        let observed = host::Round { action, reply };
        let n = s.history.push(packet_row::<Q, V>(action, reply));
        causal::check_append(s.raw.history, raw.history, action.signal);
        assert(n.drop_last() =~= s.history);
        assert(aux::project(n) == aux::project(s.history).push(observed));
        assert(causal::external_row(observed) == causal::packet_row(row));
        assert(causal::external_history(aux::project(n)) =~=
            causal::external_history(aux::project(s.history)).push(causal::external_row(observed)));
        assert(causal::packet_history(raw.history) =~=
            causal::packet_history(s.raw.history).push(causal::packet_row(row)));
    }
}

/// A stop immediately after an authorized observation uses the full view.
/// The auxiliary Local step consumes one unit of actual machine fuel.
pub proof fn scored_auxiliary_stop<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: Setup<P, B, C, G, K, Q, V, Seed>,
    s: m::State<State<B, C, G, K, Q, V>>, request: Q, next: K, value: V, fuel: nat,
)
    requires selected(p, s.local) == Some(Selected::Auxiliary(request, next, value)),
        fuel > 0,
        ({
            let z = driver::<D, _, _, _, _, _, _, _, _>(p);
            let after = m::step(channels, z, s, m::Command::Local);
            fuel == 1 || (z.choose)(after.local).is_none()
        }),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p);
        let stop = m::run(channels, z, s, fuel);
        let full = s.local.history.push(auxiliary_row(request, value));
        &&& stop.raw == s.local.raw
        &&& stop.history == full
        &&& (z.vote)(stop) == (p.test)(p.tape, full)
    }),
{
    let z = driver::<D, _, _, _, _, _, _, _, _>(p);
    let after = m::step(channels, z, s, m::Command::Local);
    auxiliary_step::<D, _, _, _, _, _, _, _, _>(channels, p, s, request, next, value);
    reveal_with_fuel(m::run, 2);
    assert(m::run(channels, z, s, fuel) == after.local);
}

/// The fee prices the machine which actually observes the typed history.
pub proof fn scored_fee<N: noise::Primitives, D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    roster: hybrid::Roster, p: Setup<P, B, C, G, K, Q, V, Seed>,
    initial: State<B, C, G, K, Q, V>, fuel: nat, precision: nat, caps: Seq<nat>,
)
    requires two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(roster, seq![], driver::<D, _, _, _, _, _, _, _, _>(p),
            initial, fuel, precision, caps),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p);
        let left = hybrid::score::<N, _>(roster, seq![], z, initial, fuel, true);
        let right = hybrid::score::<N, _>(roster, seq![], z, initial, fuel, false);
        traffic::dist(precision * left, precision * right) <=
            hybrid::sensitive::charges::<N, _>(roster, z, initial, fuel, precision, caps)(seq![])
    }),
{
    let z = driver::<D, _, _, _, _, _, _, _, _>(p);
    hybrid::sensitive::telescope::<N, _>(roster, seq![], z, initial, fuel, precision, caps);
}

}
