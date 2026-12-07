//! Feed the full authorized view to each original physical-session step.
use crate::{
    auxiliary as aux, causal, envelope as host, hybrid, invocation, machine as m, native_scored as native,
    packet_chunks as chunks, repoll, rows, scored, timed_return as timed, typed_application as typed,
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub struct Public<V> {
    pub base: aux::Public<native::Notice<V>>,
    pub timing: Option<rows::Observation>,
}

pub type Action<Q> = timed::Action<Q>;
pub type Round<Q, V> = host::Round<Action<Q>, Public<V>, aux::Private>;
pub type History<Q, V> = Seq<Round<Q, V>>;
pub type Base<B, C, G, K, Q, V> = repoll::State<native::Body<B, C, G, K, Q, V>>;

pub struct State<S, Q, V> {
    pub base: S,
    pub journal: History<Q, V>,
}

pub type Session<B, C, G, K, Q, V> = State<Base<B, C, G, K, Q, V>, Q, V>;

#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(Z)]
pub struct Setup<P: Primitives, B, C, G, K, Q, V, Z> {
    pub native: native::Setup<P, B, C, G, K, Q, V, Z>,
    pub work: native::Work<Z, Q, V>,
    pub pace: native::Pace<Z, Q, V>,
    pub enter: native::Enter<K, Q, V>,
    pub finish: native::Return<K, Q, V>,
    pub poll: repoll::License<K, Q, V>,
    pub permit: timed::Permit<Q, V>,
    pub policy: host::Policy<Z, Action<Q>, Public<V>>,
    pub test: host::Test<Z, Action<Q>, Public<V>, aux::Private>,
}

pub open spec fn enrich<Q, V>(row: timed::BaseRound<Q, V>, timing: Option<rows::Observation>) -> Round<Q, V> {
    host::Round {
        action: row.action,
        reply: host::Reply {
            host: Public { base: row.reply.host, timing },
            environment: row.reply.environment,
        },
    }
}

pub open spec fn original<Q, V>(row: Round<Q, V>) -> timed::BaseRound<Q, V> {
    host::Round { action: row.action,
        reply: host::Reply { host: row.reply.host.base, environment: row.reply.environment } }
}

pub open spec fn strip<Q, V>(journal: History<Q, V>) -> aux::History<native::Request<Q>, native::Notice<V>> {
    journal.map(|_, row| original(row))
}

pub proof fn strip_append<Q, V>(history: History<Q, V>, row: timed::BaseRound<Q, V>, timing: Option<rows::Observation>)
    ensures strip(history.push(enrich(row, timing))) == strip(history).push(row),
        original(enrich(row, timing)) == row,
{
    assert(strip(history.push(enrich(row, timing))) =~= strip(history).push(row));
}

pub open spec fn selected<P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, s: Session<B, C, G, K, Q, V>,
) -> Option<Action<Q>> {
    host::host_action(p.policy, p.native.tape, s.journal)
}

pub open spec fn fixed<Z, Q, V>(action: Option<Action<Q>>) -> native::Policy<Z, Q, V> {
    |_, _| action
}

// Fresh normal commands come from the timed view. Pending still needs the
// independent intended receive from the underlying original policy.
pub open spec fn scoped<P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, action: Option<Action<Q>>,
) -> native::Setup<P, B, C, G, K, Q, V, Z> {
    match action {
        Some(aux::Action::Packet(_)) | Some(aux::Action::Auxiliary(native::Request::Observe(_))) =>
            scored::Setup { policy: fixed(action), ..p },
        _ => p,
    }
}

pub open spec fn underlying<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, s: Session<B, C, G, K, Q, V>,
) -> m::Driver<Base<B, C, G, K, Q, V>> {
    let action = selected(p, s);
    repoll::driver::<D, _, _, _, _, _, _, _, _>(scoped(p.native, action), p.work, p.pace,
        fixed(action), p.enter, p.finish, p.poll)
}

pub open spec fn timing_at<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, s: Session<B, C, G, K, Q, V>, event: m::Event,
) -> Option<rows::Observation> {
    let action = selected(p, s);
    let native_setup = scoped(p.native, action);
    let outer = fixed(action);
    let finish = repoll::limit_return(p.finish, s.base.last_sample);
    let b = s.base.inner.body;
    let view = host::host_view(b.history);
    if !(event is Local) || repoll::repoll_at(native_setup, outer, p.poll, s.base).is_some() {
        None
    } else {
        match native::plan::<D, _, _, _, _, _, _, _, _>(native_setup, p.work, p.pace, outer, p.enter, finish, s.base.inner) {
            native::Plan::Return(frozen, next) => {
                let call = frozen.call;
                match finish(b.auxiliary, view, call.action, call.observation.request) {
                    Some((state, _, observation)) if state == next && (p.permit)(view, call.action, observation) =>
                        Some(observation),
                    _ => None,
                }
            },
            _ => None,
        }
    }
}

pub open spec fn coherent<B, C, G, K, Q, V>(s: Session<B, C, G, K, Q, V>) -> bool {
    strip(s.journal) == s.base.inner.body.history
}

pub open spec fn lift<B, C, G, K, Q, V>(
    s: Session<B, C, G, K, Q, V>, after: Base<B, C, G, K, Q, V>,
    action: Option<Action<Q>>, timing: Option<rows::Observation>,
) -> Session<B, C, G, K, Q, V> {
    let old = s.base.inner.body.history;
    let seen = after.inner.body.history;
    let row = seen.last();
    let journal = if seen == old.push(row) && action == Some(row.action) {
        let permitted = if row.action is Packet && row.reply.host is Packet { timing } else { None };
        s.journal.push(enrich(row, permitted))
    } else { s.journal };
    State { base: after, journal }
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>,
) -> m::Driver<Session<B, C, G, K, Q, V>> {
    m::Driver {
        choose: |s: Session<B, C, G, K, Q, V>| if coherent(s) {
            (underlying::<D, _, _, _, _, _, _, _, _>(p, s).choose)(s.base)
        } else { None },
        receive: |s: Session<B, C, G, K, Q, V>, event| if coherent(s) {
            let base = underlying::<D, _, _, _, _, _, _, _, _>(p, s);
            lift(s, (base.receive)(s.base, event), selected(p, s), timing_at::<D, _, _, _, _, _, _, _, _>(p, s, event))
        } else { s },
        vote: |s: Session<B, C, G, K, Q, V>| (p.test)(p.native.tape, s.journal),
    }
}

pub open spec fn initial<B, C, G, K, Q, V>(body: native::Body<B, C, G, K, Q, V>)
    -> Session<B, C, G, K, Q, V> {
    State {
        base: repoll::State { inner: native::State { body, outstanding: None }, last_sample: None },
        journal: body.history.map(|_, row| enrich(row, None)),
    }
}

pub proof fn clean_initial<B, C, G, K, Q, V>(body: native::Body<B, C, G, K, Q, V>)
    ensures ({
        let s = initial(body);
        &&& coherent(s)
        &&& s.base.inner.outstanding.is_none()
        &&& s.base.last_sample.is_none()
    }),
{
    assert(strip(initial(body).journal) =~= body.history);
}

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat,
) -> typed::Experiment<Session<B, C, G, K, Q, V>, Z, Action<Q>, Public<V>, aux::Private> {
    typed::Experiment {
        roster, driver: driver::<D, _, _, _, _, _, _, _, _>(p),
        initial: initial(body), fuel,
        journal: |s: Session<B, C, G, K, Q, V>| s.journal,
        policy: p.policy, test: p.test,
    }
}

pub proof fn scoped_normal<P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, action: Action<Q>, view: native::View<Q, V>, tape: Z,
)
    requires action is Packet || action matches aux::Action::Auxiliary(native::Request::Observe(_)),
    ensures ({
        let local = scoped(p, Some(action));
        &&& (local.policy)(tape, view) == Some(action)
        &&& local.raw == p.raw && local.authority == p.authority && local.tape == p.tape
    }),
{}

pub proof fn scoped_pending<P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, action: causal::Action, request: rows::Request,
)
    ensures scoped(p, Some(aux::Action::Auxiliary(native::Request::Pending(action, request)))) == p,
{}

pub proof fn lifted_step<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, channels: Seq<m::Channel>,
    before: m::State<Session<B, C, G, K, Q, V>>, command: m::Command,
)
    requires coherent(before.local),
        (underlying::<D, _, _, _, _, _, _, _, _>(p, before.local).choose)(before.local.base) == Some(command),
    ensures ({
        let s = before.local;
        let z = driver::<D, _, _, _, _, _, _, _, _>(p);
        let base = underlying::<D, _, _, _, _, _, _, _, _>(p, s);
        let old = s.base.inner.body.history;
        let next = m::step(channels, z, before, command);
        let next_raw = m::step(channels, base, m::State { local: s.base, phases: before.phases }, command);
        let seen = next_raw.local.inner.body.history;
        &&& (z.choose)(s) == Some(command)
        &&& next.local.base == next_raw.local && next.phases == next_raw.phases
        &&& (z.vote)(next.local) == (p.test)(p.native.tape, next.local.journal)
        &&& (seen == old ==> next.local.journal == s.journal && coherent(next.local))
        &&& (seen == old.push(seen.last()) && selected(p, s) == Some(seen.last().action) ==>
            coherent(next.local) && next.local.journal == s.journal.push(next.local.journal.last())
                && original(next.local.journal.last()) == seen.last())
        &&& (seen != old && !(seen == old.push(seen.last()) && selected(p, s) == Some(seen.last().action)) ==>
            next.local.journal == s.journal && !coherent(next.local) && (z.choose)(next.local).is_none())
    }),
{
    let s = before.local;
    let z = driver::<D, _, _, _, _, _, _, _, _>(p);
    let base = underlying::<D, _, _, _, _, _, _, _, _>(p, s);
    let next = m::step(channels, z, before, command);
    let b = m::step(channels, base, m::State { local: s.base, phases: before.phases }, command);
    match command {
        m::Command::Launch(_) => {},
        m::Command::Submit(..) => {},
        m::Command::Local => {},
    }
    let seen = b.local.inner.body.history;
    let old = s.base.inner.body.history;
    if seen == old {
        assert(seen != old.push(seen.last()));
    }
    if seen == old.push(seen.last()) && selected(p, s) == Some(seen.last().action) {
        let row = next.local.journal.last();
        assert(next.local.journal == s.journal.push(row));
        strip_append(s.journal, seen.last(), row.reply.host.timing);
    }
}

pub proof fn outer_stop<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, s: Session<B, C, G, K, Q, V>,
)
    requires selected(p, s).is_none(),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p).choose)(s).is_none(),
{
    repoll::outer_stop::<D, _, _, _, _, _, _, _, _>(p.native, p.work, p.pace, fixed(None),
        p.enter, p.finish, p.poll, s.base);
}

pub proof fn certified_first_return<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, channels: Seq<m::Channel>,
    at: chunks::Cursor<Session<B, C, G, K, Q, V>>, frozen: native::Frozen,
    stop: rows::Stopped, observation: rows::Observation, next: K,
)
    requires ({
        let s = at.state.local;
        let b = s.base.inner.body;
        let view = host::host_view(b.history);
        let choice = aux::Action::Packet(frozen.call.action);
        let local = scoped(p.native, Some(choice));
        &&& coherent(s) && at.remaining > 0 && s.base.inner.outstanding == Some(frozen)
        &&& !b.broken && b.held.is_none() && selected(p, s) == Some(choice)
        &&& repoll::limit_return(p.finish, s.base.last_sample)(
            b.auxiliary, view, frozen.call.action, frozen.call.observation.request) == Some((next, stop, observation))
        &&& invocation::releasable::<D, _, _, _, _>(native::frozen_setup(local.raw, b.raw, frozen),
            b.raw, frozen.call, stop, observation, true)
        &&& (p.permit)(view, frozen.call.action, observation)
    }),
    ensures ({
        let s = at.state.local;
        let z = driver::<D, _, _, _, _, _, _, _, _>(p);
        let after = chunks::advance(channels, z, at, 1);
        let row = after.state.local.journal.last();
        let raw = after.state.local.base.inner.body.raw.history.last();
        &&& (z.choose)(s) == Some(m::Command::Local) && after.remaining + 1 == at.remaining
        &&& after.state.local.journal == s.journal.push(row)
        &&& coherent(after.state.local)
        &&& after.state.phases == at.state.phases
        &&& after.state.local.base.inner.outstanding.is_none()
        &&& after.state.local.base.last_sample.is_none()
        &&& row.action == aux::Action::Packet(frozen.call.action)
        &&& row.reply.host.base == aux::Public::Packet(causal::reply(Some(raw)).host)
        &&& row.reply.host.timing == Some(observation)
        &&& row.reply.environment == raw.private && raw.private == seq![]
        &&& (z.vote)(after.state.local) == (p.test)(p.native.tape, after.state.local.journal)
    }),
{
    let s = at.state.local;
    let action = selected(p, s);
    let local = scoped(p.native, action);
    let outer = fixed::<Z, Q, V>(action);
    let finish = repoll::limit_return(p.finish, s.base.last_sample);
    let native_at = chunks::Cursor {
        state: m::State { local: s.base.inner, phases: at.state.phases },
        remaining: at.remaining,
    };
    assert(repoll::repoll_at(local, outer, p.poll, s.base).is_none());
    repoll::delegates_exactly::<D, _, _, _, _, _, _, _, _>(local, p.work, p.pace, outer,
        p.enter, p.finish, p.poll, s.base, m::Event::Local);
    native::frozen_receive_returns::<D, _, _, _, _, _, _, _, _>(local, p.work, p.pace,
        outer, p.enter, finish, channels, native_at, frozen, stop, observation, next);
    timed::authorized_return::<D, _, _, _, _, _, _, _, _>(local, p.work, p.pace, outer,
        p.enter, finish, p.permit, channels, native_at, frozen, stop, observation, next);
    let z = driver::<D, _, _, _, _, _, _, _, _>(p);
    let after = chunks::advance(channels, z, at, 1);
    reveal_with_fuel(chunks::advance, 2);
    assert(timing_at::<D, _, _, _, _, _, _, _, _>(p, s, m::Event::Local) == Some(observation));
    lifted_step::<D, _, _, _, _, _, _, _, _>(p, channels, at.state, m::Command::Local);
    let got = after.state.local.journal.last();
    assert(after.state.local.journal == s.journal.push(got));
}

pub proof fn timing_denied_uses_base_row<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, s: Session<B, C, G, K, Q, V>, event: m::Event,
)
    requires coherent(s), ({
        let view = host::host_view(s.base.inner.body.history);
        forall|action: causal::Action, o: rows::Observation| !#[trigger] (p.permit)(view, action, o)
    }),
    ensures ({
        let base = underlying::<D, _, _, _, _, _, _, _, _>(p, s);
        let after = (base.receive)(s.base, event);
        let seen = after.inner.body.history;
        let z = driver::<D, _, _, _, _, _, _, _, _>(p);
        &&& timing_at::<D, _, _, _, _, _, _, _, _>(p, s, event).is_none()
        &&& seen == s.base.inner.body.history.push(seen.last()) && selected(p, s) == Some(seen.last().action) ==>
            (z.receive)(s, event).journal == s.journal.push(enrich(seen.last(), None))
    }),
{}

} // verus!
