//! Admit one licensed physical pending receive and return it to the scored journal.
use crate::{auxiliary as aux, causal, envelope as host, feed, held, invocation, machine as m,
    mixed, ordinary, packet_chunks as chunks, rows, scored, session, session_application as cuts};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub enum Request<Q> { Observe(Q), Pending(causal::Action, rows::Request) }
pub enum Notice<V> { Observed(V), Pending(rows::Observation) }
pub type Body<B, C, G, K, Q, V> = scored::State<B, C, G, K, Request<Q>, Notice<V>>;
pub type Setup<P, B, C, G, K, Q, V, Z> = scored::Setup<P, B, C, G, K, Request<Q>, Notice<V>, Z>;
pub type Policy<Z, Q, V> = aux::Policy<Z, Request<Q>, Notice<V>>;
pub type Work<Z, Q, V> = session::Work<Z, Request<Q>, Notice<V>>;
pub type Pace<Z, Q, V> = Option<held::Pace<Z, Request<Q>, Notice<V>>>;
pub type View<Q, V> = aux::View<Request<Q>, Notice<V>>;
pub type Enter<K, Q, V> = spec_fn(K, View<Q, V>, causal::Action, rows::Request)
    -> Option<(K, Seq<u8>, rows::Stopped)>;
pub type Return<K, Q, V> = spec_fn(K, View<Q, V>, causal::Action, rows::Request)
    -> Option<(K, rows::Stopped, rows::Observation)>;

pub struct Frozen {
    pub call: invocation::Invocation,
    pub work: mixed::Trace,
}

pub struct State<S> {
    pub body: S,
    pub outstanding: Option<Frozen>,
}

pub enum Plan<K> { Normal, Pending(Frozen, K), Return(Frozen, K), Stop }

pub open spec fn normal<P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>,
) -> Setup<P, B, C, G, K, Q, V, Z> {
    scored::Setup {
        policy: |tape, view| match (p.policy)(tape, view) {
            Some(aux::Action::Auxiliary(Request::Pending(..))) => None,
            action => action,
        },
        authority: |state, view, request| match (request, (p.authority)(state, view, request)) {
            (Request::Observe(_), Some((next, Notice::Observed(value)))) => Some((next, Notice::Observed(value))),
            _ => None,
        },
        ..p
    }
}

pub open spec fn frozen_setup<P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    s: ordinary::State<B, C, G>, frozen: Frozen,
) -> ordinary::Setup<P, B, C, G> {
    feed::install(p, feed::key(s.history), frozen.call.action, frozen.work)
}

pub open spec fn normal_action<P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, pace: Pace<Z, Q, V>, b: Body<B, C, G, K, Q, V>,
) -> Option<aux::Action<Request<Q>>> {
    match session::pace_at(pace, p.tape, b) {
        held::Decision::Resume => match b.held {
            Some(action) => Some(aux::Action::Packet(action)),
            None => host::host_action(normal(p).policy, p.tape, b.history),
        },
        held::Decision::Observe(request) => Some(aux::Action::Auxiliary(request)),
        held::Decision::Stop => None,
    }
}

pub open spec fn plan<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, work: Work<Z, Q, V>, pace: Pace<Z, Q, V>, outer: Policy<Z, Q, V>,
    enter: Enter<K, Q, V>, finish: Return<K, Q, V>, s: State<Body<B, C, G, K, Q, V>>,
) -> Plan<K> {
    let b = s.body;
    let view = host::host_view(b.history);
    let ask = outer(p.tape, view);
    match s.outstanding {
        Some(frozen) => {
            let call = frozen.call;
            let fed = frozen_setup(p.raw, b.raw, frozen);
            if !b.broken && b.held.is_none() && ask == Some(aux::Action::Packet(call.action)) {
                match finish(b.auxiliary, view, call.action, call.observation.request) {
                    Some((next, stop, observation)) if invocation::releasable::<D, _, _, _, _>(
                        fed, b.raw, call, stop, observation, true,
                    ) => Plan::Return(frozen, next),
                    _ => Plan::Stop,
                }
            } else { Plan::Stop }
        },
        None => match ask {
            Some(aux::Action::Auxiliary(Request::Pending(action, request))) => {
                if !b.broken && b.held.is_none() && feed::selected(p.policy, p.tape, b.history) == Some(action)
                    && feed::eligible(p.raw, b.raw, action) {
                    let charged = work(p.tape, view, action);
                    let fed = feed::install(p.raw, feed::key(b.raw.history), action, charged);
                    match enter(b.auxiliary, view, action, request) {
                        Some((next, seen, stop)) => match invocation::admitted::<D, _, _, _, _>(
                            fed, b.raw, action, seen, stop, request, true,
                        ) {
                            Some(call) => Plan::Pending(Frozen { call, work: charged }, next),
                            None => Plan::Stop,
                        },
                        None => Plan::Stop,
                    }
                } else { Plan::Stop }
            },
            Some(action) if normal_action(p, pace, b) == Some(action) => Plan::Normal,
            _ => Plan::Stop,
        },
    }
}

pub open spec fn pending_row<Q, V>(call: invocation::Invocation) -> aux::Round<Request<Q>, Notice<V>> {
    scored::auxiliary_row(Request::Pending(call.action, call.observation.request), Notice::Pending(call.observation))
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, work: Work<Z, Q, V>, pace: Pace<Z, Q, V>, outer: Policy<Z, Q, V>,
    enter: Enter<K, Q, V>, finish: Return<K, Q, V>,
) -> m::Driver<State<Body<B, C, G, K, Q, V>>> {
    let base = session::driver::<D, _, _, _, _, _, _, _, _>(normal(p), work, pace);
    m::Driver {
        choose: |s: State<Body<B, C, G, K, Q, V>>| match plan::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, s) {
            Plan::Pending(..) | Plan::Return(..) => Some(m::Command::Local),
            Plan::Normal => (base.choose)(s.body),
            Plan::Stop => None,
        },
        receive: |s: State<Body<B, C, G, K, Q, V>>, event| match plan::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, s) {
            Plan::Pending(frozen, next) if event is Local => State {
                body: scored::State { auxiliary: next,
                    history: s.body.history.push(pending_row(frozen.call)), ..s.body },
                outstanding: Some(frozen),
            },
            Plan::Return(frozen, next) if event is Local => {
                let fed = frozen_setup(p.raw, s.body.raw, frozen);
                let raw = ordinary::take::<D, _, _, _, _>(fed, s.body.raw, event);
                let body = scored::record_packet(s.body, frozen.call.action, raw);
                State { body: scored::State { auxiliary: next, ..body }, outstanding: None }
            },
            Plan::Normal => State { body: (base.receive)(s.body, event), ..s },
            _ => s,
        },
        vote: |s: State<Body<B, C, G, K, Q, V>>| (base.vote)(s.body),
    }
}

pub proof fn pending_first_return<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, work: Work<Z, Q, V>, pace: Pace<Z, Q, V>, outer: Policy<Z, Q, V>,
    enter: Enter<K, Q, V>, finish: Return<K, Q, V>, channels: Seq<m::Channel>,
    at: chunks::Cursor<State<Body<B, C, G, K, Q, V>>>, action: causal::Action, request: rows::Request,
    seen: Seq<u8>, stop: rows::Stopped, next: K, call: invocation::Invocation,
)
    requires ({
        let s = at.state.local;
        let b = s.body;
        let view = host::host_view(b.history);
        let fed = feed::install(p.raw, feed::key(b.raw.history), action, work(p.tape, view, action));
        &&& at.remaining > 0 && s.outstanding.is_none() && !b.broken && b.held.is_none()
        &&& outer(p.tape, view) == Some(aux::Action::Auxiliary(Request::Pending(action, request)))
        &&& feed::selected(p.policy, p.tape, b.history) == Some(action) && feed::eligible(p.raw, b.raw, action)
        &&& enter(b.auxiliary, view, action, request) == Some((next, seen, stop))
        &&& invocation::admitted::<D, _, _, _, _>(fed, b.raw, action, seen, stop, request, true) == Some(call)
    }),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish);
        let after = chunks::advance(channels, z, at, 1);
        let s = at.state.local;
        let b = s.body;
        let row = pending_row::<Q, V>(call);
        let journal = |s: State<Body<B, C, G, K, Q, V>>| s.body.history;
        &&& (z.choose)(s) == Some(m::Command::Local) && after.remaining + 1 == at.remaining
        &&& cuts::scan(z, journal, channels, at) == (cuts::Cut { cursor: after, steps: 1, row: Some(row) })
        &&& after.state.local.body.history == b.history.push(row)
        &&& row.action == aux::Action::Auxiliary(Request::Pending(action, request))
        &&& row.reply.host == aux::Public::Auxiliary(Notice::Pending(call.observation))
        &&& row.reply.environment == Seq::empty() && call.observation.returned.is_none()
        &&& aux::project(after.state.local.body.history) == aux::project(b.history)
        &&& after.state.local.outstanding == Some(Frozen { call, work: work(p.tape, host::host_view(b.history), action) })
        &&& after.state.local.body.auxiliary == next
        &&& after.state.local.body.raw == b.raw && after.state.local.body.raw.held.is_none()
        &&& after.state.local.body.held == b.held && after.state.local.body.packet_steps == b.packet_steps
        &&& after.state.phases == at.state.phases
    }),
{
    let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish);
    let after = chunks::advance(channels, z, at, 1);
    reveal_with_fuel(chunks::advance, 2);
    assert(after.state.local.body.history.len() == at.state.local.body.history.len() + 1);
    assert(after.state.local.body.history.last() == pending_row::<Q, V>(call));
    let history = at.state.local.body.history;
    assert(history.push(pending_row::<Q, V>(call)).drop_last() =~= history);
    reveal_with_fuel(cuts::scan, 1);
}

pub proof fn frozen_receive_returns<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, work: Work<Z, Q, V>, pace: Pace<Z, Q, V>, outer: Policy<Z, Q, V>,
    enter: Enter<K, Q, V>, finish: Return<K, Q, V>, channels: Seq<m::Channel>,
    at: chunks::Cursor<State<Body<B, C, G, K, Q, V>>>, frozen: Frozen,
    stop: rows::Stopped, result: rows::Observation, next: K,
)
    requires ({
        let s = at.state.local;
        let b = s.body;
        let view = host::host_view(b.history);
        let call = frozen.call;
        &&& at.remaining > 0 && s.outstanding == Some(frozen) && !b.broken && b.held.is_none()
        &&& outer(p.tape, view) == Some(aux::Action::Packet(call.action))
        &&& finish(b.auxiliary, view, call.action, call.observation.request) == Some((next, stop, result))
        &&& invocation::releasable::<D, _, _, _, _>(frozen_setup(p.raw, b.raw, frozen), b.raw, call, stop, result, true)
    }),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish);
        let after = chunks::advance(channels, z, at, 1);
        let b = at.state.local.body;
        let action = frozen.call.action;
        let raw = ordinary::take::<D, _, _, _, _>(frozen_setup(p.raw, b.raw, frozen), b.raw, m::Event::Local);
        let original = raw.history.last();
        let row = scored::packet_row::<Request<Q>, Notice<V>>(action, causal::reply(Some(original)));
        let journal = |s: State<Body<B, C, G, K, Q, V>>| s.body.history;
        &&& (z.choose)(at.state.local) == Some(m::Command::Local) && after.remaining + 1 == at.remaining
        &&& cuts::scan(z, journal, channels, at) == (cuts::Cut { cursor: after, steps: 1, row: Some(row) })
        &&& after.state.local.outstanding.is_none() && after.state.local.body.held.is_none()
        &&& after.state.local.body.raw == raw && after.state.phases == at.state.phases
        &&& original.signal == action.signal && row.action == aux::Action::Packet(action)
        &&& after.state.local.body.history == b.history.push(row)
        &&& row.reply.environment == original.private && original.private == Seq::empty()
        &&& causal::external_history(aux::project(b.history)) == causal::packet_history(b.raw.history) ==>
            causal::external_history(aux::project(after.state.local.body.history)) == causal::packet_history(raw.history)
        &&& after.state.local.body.packet_steps == b.packet_steps + 1
        &&& after.state.local.body.auxiliary == next
        &&& (z.vote)(after.state.local) == (p.test)(p.tape, after.state.local.body.history)
    }),
{
    let b = at.state.local.body;
    let fed = frozen_setup(p.raw, b.raw, frozen);
    invocation::original_return::<D, _, _, _, _>(fed, b.raw, frozen.call, stop, result, true);
    let raw = ordinary::take::<D, _, _, _, _>(fed, b.raw, m::Event::Local);
    assert(raw.history.len() == b.raw.history.len() + 1);
    if causal::external_history(aux::project(b.history)) == causal::packet_history(b.raw.history) {
        scored::packet_journal(b, frozen.call.action, raw);
    }
    let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish);
    let after = chunks::advance(channels, z, at, 1);
    reveal_with_fuel(chunks::advance, 2);
    assert(after.state.local.body.history.len() == b.history.len() + 1);
    assert(after.state.local.body.history.last() == scored::packet_row::<Request<Q>, Notice<V>>(
        frozen.call.action, causal::reply(Some(raw.history.last()))));
    reveal_with_fuel(cuts::scan, 1);
}

pub proof fn ordinary_selection<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, work: Work<Z, Q, V>, pace: Pace<Z, Q, V>, outer: Policy<Z, Q, V>,
    enter: Enter<K, Q, V>, finish: Return<K, Q, V>, s: State<Body<B, C, G, K, Q, V>>, event: m::Event,
)
    requires s.outstanding.is_none(),
        outer(p.tape, host::host_view(s.body.history)).is_some(),
        outer(p.tape, host::host_view(s.body.history)) == normal_action(p, pace, s.body),
        !(outer(p.tape, host::host_view(s.body.history)) matches Some(aux::Action::Auxiliary(Request::Pending(..)))),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish);
        let base = session::driver::<D, _, _, _, _, _, _, _, _>(normal(p), work, pace);
        &&& (z.choose)(s) == (base.choose)(s.body)
        &&& (z.receive)(s, event) == (State { body: (base.receive)(s.body, event), ..s })
        &&& (z.vote)(s) == (base.vote)(s.body)
    }),
{}

pub proof fn outer_stop<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, work: Work<Z, Q, V>, pace: Pace<Z, Q, V>, outer: Policy<Z, Q, V>,
    enter: Enter<K, Q, V>, finish: Return<K, Q, V>, s: State<Body<B, C, G, K, Q, V>>,
)
    requires outer(p.tape, host::host_view(s.body.history)).is_none(),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish).choose)(s).is_none(),
{}

pub proof fn other_action_cannot_release<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, work: Work<Z, Q, V>, pace: Pace<Z, Q, V>, outer: Policy<Z, Q, V>,
    enter: Enter<K, Q, V>, finish: Return<K, Q, V>, s: State<Body<B, C, G, K, Q, V>>, frozen: Frozen,
)
    requires s.outstanding == Some(frozen),
        outer(p.tape, host::host_view(s.body.history)) != Some(aux::Action::Packet(frozen.call.action)),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish).choose)(s).is_none(),
{}

pub proof fn no_entry_without_authority<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, work: Work<Z, Q, V>, pace: Pace<Z, Q, V>, outer: Policy<Z, Q, V>,
    enter: Enter<K, Q, V>, finish: Return<K, Q, V>, s: State<Body<B, C, G, K, Q, V>>,
    action: causal::Action, request: rows::Request,
)
    requires s.outstanding.is_none(),
        outer(p.tape, host::host_view(s.body.history)) == Some(aux::Action::Auxiliary(Request::Pending(action, request))),
        enter(s.body.auxiliary, host::host_view(s.body.history), action, request).is_none(),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish).choose)(s).is_none(),
{}

} // verus!
