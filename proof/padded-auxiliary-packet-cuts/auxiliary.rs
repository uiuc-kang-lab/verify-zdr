//! Erase authorized non-packet cuts from the actual stopped raw packet run.
use crate::{
    causal, causal_join as base, deterministic as det, envelope as host, joint, machine as m,
    ordinary, packet_chunks as chunks,
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub enum Action<Q> {
    Auxiliary(Q),
    Packet(causal::Action),
}

pub enum Public<V> {
    Auxiliary(V),
    Packet(causal::Public),
    Unavailable,
}

pub type Private = Seq<joint::PrivateReply>;
pub type Reply<V> = host::Reply<Public<V>, Private>;
pub type Round<Q, V> = host::Round<Action<Q>, Public<V>, Private>;
pub type History<Q, V> = Seq<Round<Q, V>>;
pub type View<Q, V> = host::HostView<Action<Q>, Public<V>>;
pub type Policy<Seed, Q, V> = host::Policy<Seed, Action<Q>, Public<V>>;
pub type Test<Seed, Q, V> = host::Test<Seed, Action<Q>, Public<V>, Private>;

pub struct State<B, C, G, K> {
    pub packet: base::Model<B, C, G>,
    pub auxiliary: K,
}

// The trusted source certifies a public auxiliary reply of the original type.
// It cannot return packet state or an environment-private delivery.
pub type Authority<K, Q, V> = spec_fn(K, View<Q, V>, Q) -> Option<(K, V)>;

pub open spec fn project<Q, V>(history: History<Q, V>) -> causal::History
    decreases history.len(),
{
    if history.len() == 0 {
        Seq::empty()
    } else {
        let prefix = project(history.drop_last());
        let row = history.last();
        match (row.action, row.reply.host) {
            (Action::Packet(action), Public::Packet(public)) => prefix.push(host::Round {
                action, reply: host::Reply { host: public, environment: row.reply.environment },
            }),
            _ => prefix,
        }
    }
}

pub open spec fn next<D: Hash, P: Primitives, B, C, G, K, Q, V>(
    p: ordinary::Setup<P, B, C, G>, authority: Authority<K, Q, V>,
) -> det::Next<State<B, C, G, K>, Action<Q>, Public<V>, Private>
{
    |s: State<B, C, G, K>, history: History<Q, V>, action| match action {
        Action::Auxiliary(request) => match authority(s.auxiliary, host::host_view(history), request) {
            Some((auxiliary, notice)) => (
                State { auxiliary, ..s },
                host::Reply { host: Public::Auxiliary(notice), environment: Seq::empty() },
            ),
            None => (s, host::Reply { host: Public::Unavailable, environment: Seq::empty() }),
        },
        Action::Packet(packet) => {
            let row = base::model_next::<D, _, _, _, _>(p)(s.packet, project(history), packet);
            (State { packet: row.0, ..s },
                host::Reply { host: Public::Packet(row.1.host), environment: row.1.environment })
        },
    }
}

pub proof fn auxiliary_cut<D: Hash, P: Primitives, B, C, G, K, Q, V>(
    p: ordinary::Setup<P, B, C, G>, authority: Authority<K, Q, V>,
    s: State<B, C, G, K>, history: History<Q, V>, request: Q,
)
    ensures ({
        let action = Action::Auxiliary(request);
        let row = next::<D, _, _, _, _, _, _, _>(p, authority)(s, history, action);
        &&& row.0.packet == s.packet
        &&& row.1.environment == Seq::empty()
        &&& project(history.push(host::Round { action, reply: row.1 })) == project(history)
        &&& match authority(s.auxiliary, host::host_view(history), request) {
            Some((k, value)) => row.0.auxiliary == k && row.1.host == Public::Auxiliary(value),
            None => row.0 == s && row.1.host == Public::Unavailable,
        }
    }),
{
    let action = Action::Auxiliary(request);
    let row = next::<D, _, _, _, _, _, _, _>(p, authority)(s, history, action);
    let n = history.push(host::Round { action, reply: row.1 });
    assert(n.drop_last() =~= history);
}

pub open spec fn qualified<D: Hash, P: Primitives, B, C, G, K, Q, V>(
    p: ordinary::Setup<P, B, C, G>, authority: Authority<K, Q, V>,
    s: State<B, C, G, K>, history: History<Q, V>, action: Action<Q>,
) -> bool
{
    match action {
        Action::Auxiliary(request) => authority(s.auxiliary, host::host_view(history), request).is_some(),
        Action::Packet(a) => {
            let cut = causal::follow::<D, _, _, _, _>(s.packet.channels, p, s.packet.cursor, a);
            causal::selected(p, s.packet.cursor.state.local) == Some(a) && cut.row.is_some()
        },
    }
}

pub proof fn packet_cut<D: Hash, P: Primitives, B, C, G, K, Q, V>(
    p: ordinary::Setup<P, B, C, G>, authority: Authority<K, Q, V>,
    s: State<B, C, G, K>, history: History<Q, V>, packet: causal::Action,
)
    requires qualified::<D, _, _, _, _, _, _, _>(p, authority, s, history, Action::Packet(packet)),
        causal::external_history(project(history)) == causal::packet_history(s.packet.cursor.state.local.history),
    ensures ({
        let action = Action::Packet(packet);
        let at = s.packet.cursor;
        let cut = causal::follow::<D, _, _, _, _>(s.packet.channels, p, at, packet);
        let driver = ordinary::driver::<D, _, _, _, _>(p);
        let row = next::<D, _, _, _, _, _, _, _>(p, authority)(s, history, action);
        let completed = history.push(host::Round { action, reply: row.1 });
        &&& row.0.auxiliary == s.auxiliary
        &&& row.0.packet.channels == s.packet.channels
        &&& row.0.packet.cursor == chunks::advance(s.packet.channels, driver, at, cut.steps)
        &&& row.0.packet.cursor.remaining + cut.steps == at.remaining
        &&& cut.steps > 0
        &&& causal::external_history(project(completed))
            == causal::packet_history(row.0.packet.cursor.state.local.history)
    }),
{
    let cs = s.packet.channels;
    let at = s.packet.cursor;
    let cut = causal::follow::<D, _, _, _, _>(cs, p, at, packet);
    let observed = cut.row.unwrap();
    let action = Action::Packet(packet);
    let row = next::<D, _, _, _, _, _, _, _>(p, authority)(s, history, action);
    let completed = history.push(host::Round { action, reply: row.1 });
    let packet_round = host::Round { action: packet, reply: causal::reply(cut.row) };
    causal::reached::<D, _, _, _, _>(cs, p, at, packet);
    causal::preserve_row(observed);
    assert(completed.drop_last() =~= history);
    assert(project(completed) == project(history).push(packet_round));
    assert(causal::external_row(packet_round) == causal::packet_row(observed));
    assert(causal::external_history(project(completed)) =~=
        causal::external_history(project(history)).push(causal::external_row(packet_round)));
    assert(causal::packet_history(row.0.packet.cursor.state.local.history) =~=
        causal::packet_history(at.state.local.history).push(causal::packet_row(observed)));
}

pub open spec fn scheduled<Seed, D: Hash, P: Primitives, B, C, G, K, Q, V>(
    p: ordinary::Setup<P, B, C, G>, authority: Authority<K, Q, V>,
    policy: Policy<Seed, Q, V>, tape: Seed, s: State<B, C, G, K>, history: History<Q, V>, depth: nat,
) -> bool
    decreases depth,
{
    depth == 0 || match host::host_action(policy, tape, history) {
        None => true,
        Some(action) => {
            let row = next::<D, _, _, _, _, _, _, _>(p, authority)(s, history, action);
            &&& qualified::<D, _, _, _, _, _, _, _>(p, authority, s, history, action)
            &&& scheduled::<_, D, _, _, _, _, _, _, _>(p, authority, policy, tape, row.0,
                history.push(host::Round { action, reply: row.1 }), (depth - 1) as nat)
        },
    }
}

proof fn advance_split<S>(cs: Seq<m::Channel>, driver: m::Driver<S>, at: chunks::Cursor<S>,
    first: nat, rest: nat)
    ensures chunks::advance(cs, driver, chunks::advance(cs, driver, at, first), rest)
        == chunks::advance(cs, driver, at, first + rest),
    decreases first,
{
    reveal_with_fuel(chunks::advance, 2);
    if first > 0 && at.remaining > 0 {
        if let Some(command) = (driver.choose)(at.state.local) {
            let next = chunks::Cursor {
                state: m::step(cs, driver, at.state, command),
                remaining: (at.remaining - 1) as nat,
            };
            advance_split(cs, driver, next, (first - 1) as nat, rest);
        }
    }
}

proof fn advance_run<S>(cs: Seq<m::Channel>, driver: m::Driver<S>, at: chunks::Cursor<S>, steps: nat)
    requires steps <= at.remaining,
    ensures chunks::advance(cs, driver, at, steps).state.local == m::run(cs, driver, at.state, steps),
    decreases steps,
{
    if steps > 0 {
        if let Some(command) = (driver.choose)(at.state.local) {
            let next = chunks::Cursor {
                state: m::step(cs, driver, at.state, command),
                remaining: (at.remaining - 1) as nat,
            };
            advance_run(cs, driver, next, (steps - 1) as nat);
        }
    }
}

pub proof fn stopped<Seed, D: Hash, P: Primitives, B, C, G, K, Q, V>(
    p: ordinary::Setup<P, B, C, G>, authority: Authority<K, Q, V>,
    policy: Policy<Seed, Q, V>, tape: Seed, s: State<B, C, G, K>, history: History<Q, V>, depth: nat,
)
    requires scheduled::<_, D, _, _, _, _, _, _, _>(p, authority, policy, tape, s, history, depth),
        causal::external_history(project(history)) == causal::packet_history(s.packet.cursor.state.local.history),
    ensures ({
        let out = det::end(next::<D, _, _, _, _, _, _, _>(p, authority), policy, tape, s, history, depth);
        let driver = ordinary::driver::<D, _, _, _, _>(p);
        let start = s.packet.cursor;
        let final_cursor = out.0.packet.cursor;
        let used = (start.remaining - final_cursor.remaining) as nat;
        &&& out.0.packet.channels == s.packet.channels
        &&& final_cursor.remaining <= start.remaining
        &&& final_cursor == chunks::advance(s.packet.channels, driver, start, used)
        &&& final_cursor.state.local == m::run(s.packet.channels, driver, start.state, used)
        &&& causal::external_history(project(out.1)) == causal::packet_history(final_cursor.state.local.history)
    }),
    decreases depth,
{
    let update = next::<D, _, _, _, _, _, _, _>(p, authority);
    let driver = ordinary::driver::<D, _, _, _, _>(p);
    let start = s.packet.cursor;
    let cs = s.packet.channels;
    if depth > 0 {
        if let Some(action) = host::host_action(policy, tape, history) {
            let row = update(s, history, action);
            let live = history.push(host::Round { action, reply: row.1 });
            match action {
                Action::Auxiliary(q) => auxiliary_cut::<D, _, _, _, _, _, _, _>(p, authority, s, history, q),
                Action::Packet(a) => packet_cut::<D, _, _, _, _, _, _, _>(p, authority, s, history, a),
            }
            let middle = row.0.packet.cursor;
            let front = (start.remaining - middle.remaining) as nat;
            assert(row.0.packet.channels == cs);
            assert(middle.remaining <= start.remaining);
            assert(middle == chunks::advance(cs, driver, start, front));
            stopped::<_, D, _, _, _, _, _, _, _>(p, authority, policy, tape, row.0, live, (depth - 1) as nat);
            let out = det::end(update, policy, tape, row.0, live, (depth - 1) as nat);
            let tail = (middle.remaining - out.0.packet.cursor.remaining) as nat;
            advance_split(cs, driver, start, front, tail);
            assert(front + tail == (start.remaining - out.0.packet.cursor.remaining) as nat);
            advance_run(cs, driver, start, front + tail);
        }
    }
}

// The ordinary test is evaluated at exactly the consumed packet prefix.
// The equality premise is needed if an augmented test uses extra public data.
pub proof fn stopped_ballot<Seed, D: Hash, P: Primitives, B, C, G, K, Q, V>(
    p: ordinary::Setup<P, B, C, G>, authority: Authority<K, Q, V>,
    policy: Policy<Seed, Q, V>, tape: Seed, test: Test<Seed, Q, V>,
    s: State<B, C, G, K>, history: History<Q, V>, depth: nat,
)
    requires scheduled::<_, D, _, _, _, _, _, _, _>(p, authority, policy, tape, s, history, depth),
        causal::external_history(project(history)) == causal::packet_history(s.packet.cursor.state.local.history),
        ({
            let end = det::end(next::<D, _, _, _, _, _, _, _>(p, authority), policy, tape, s, history, depth);
            test(tape, end.1) == ordinary::vote(p, end.0.packet.cursor.state.local)
        }),
    ensures ({
        let update = next::<D, _, _, _, _, _, _, _>(p, authority);
        let end = det::end(update, policy, tape, s, history, depth);
        let used = (s.packet.cursor.remaining - end.0.packet.cursor.remaining) as nat;
        let raw_driver = ordinary::driver::<D, _, _, _, _>(p);
        det::vote(update, policy, tape, test, s, history, depth)
            == (raw_driver.vote)(m::run(s.packet.channels, raw_driver, s.packet.cursor.state, used))
    }),
{
    stopped::<_, D, _, _, _, _, _, _, _>(p, authority, policy, tape, s, history, depth);
}

}
