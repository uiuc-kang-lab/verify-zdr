//! Record successive licensed pending observations of the same physical receive.
use crate::{auxiliary as aux, causal, envelope as host, machine as m, native_scored as native,
    packet_chunks as chunks, rows, scored, session_application as cuts};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub struct State<S> {
    pub inner: native::State<S>,
    pub last_sample: Option<u64>,
}

pub type Body<B, C, G, K, Q, V> = native::Body<B, C, G, K, Q, V>;
pub type License<K, Q, V> = spec_fn(K, native::View<Q, V>, causal::Action, rows::Request)
    -> Option<(K, rows::Stopped)>;

pub open spec fn eligible(frozen: native::Frozen, last: Option<u64>, stop: rows::Stopped,
    observation: rows::Observation,
) -> bool {
    let first = frozen.call.observation;
    &&& stop.response == Some(observation) && rows::reached(stop, observation)
    &&& observation.request == first.request && observation.entry == first.entry
    &&& observation.returned.is_none() && first.returned.is_none()
    &&& first.sample <= observation.sample
    &&& last.is_some() ==> last.unwrap() <= observation.sample
}

pub open spec fn repoll_at<P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, outer: native::Policy<Z, Q, V>, permit: License<K, Q, V>,
    s: State<Body<B, C, G, K, Q, V>>,
) -> Option<(K, rows::Observation)> {
    let b = s.inner.body;
    let view = host::host_view(b.history);
    match s.inner.outstanding {
        Some(frozen) if !b.broken && b.held.is_none() && b.raw.held.is_none() && b.raw.problem.is_none()
            && outer(p.tape, view) == Some(aux::Action::Auxiliary(native::Request::Pending(
                frozen.call.action, frozen.call.observation.request,
            ))) => {
            match permit(b.auxiliary, view, frozen.call.action, frozen.call.observation.request) {
                Some((next, stop)) => match stop.response {
                    Some(observation) if eligible(frozen, s.last_sample, stop, observation) => Some((next, observation)),
                    _ => None,
                },
                None => None,
            }
        },
        _ => None,
    }
}

pub open spec fn limit_return<K, Q, V>(finish: native::Return<K, Q, V>, last: Option<u64>)
    -> native::Return<K, Q, V> {
    |state, view, action, request| {
        let answer = finish(state, view, action, request);
        if let Some(sample) = last {
            match answer {
                Some((_, _, observation)) if observation.returned matches Some(ret) && sample <= ret.after => answer,
                _ => None,
            }
        } else { answer }
    }
}

pub open spec fn row<Q, V>(frozen: native::Frozen, observation: rows::Observation)
    -> aux::Round<native::Request<Q>, native::Notice<V>> {
    native::pending_row(crate::invocation::Invocation { observation, ..frozen.call })
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: License<K, Q, V>,
) -> m::Driver<State<Body<B, C, G, K, Q, V>>> {
    m::Driver {
        choose: |s: State<Body<B, C, G, K, Q, V>>| {
            if repoll_at(p, outer, permit, s).is_some() {
                Some(m::Command::Local)
            } else {
                let base = native::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter,
                    limit_return(finish, s.last_sample));
                (base.choose)(s.inner)
            }
        },
        receive: |s: State<Body<B, C, G, K, Q, V>>, event| match repoll_at(p, outer, permit, s) {
            Some((next, observation)) if event is Local => {
                let b = s.inner.body;
                let history = b.history.push(row(s.inner.outstanding.unwrap(), observation));
                let body = scored::State { auxiliary: next, history, ..b };
                State { inner: native::State { body, ..s.inner }, last_sample: Some(observation.sample) }
            },
            Some(_) => s,
            None => {
                let base = native::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter,
                    limit_return(finish, s.last_sample));
                let inner = (base.receive)(s.inner, event);
                let last_sample = if s.inner.outstanding.is_none() || inner.outstanding.is_none() {
                    None
                } else { s.last_sample };
                State { inner, last_sample }
            },
        },
        vote: |s: State<Body<B, C, G, K, Q, V>>| (p.test)(p.tape, s.inner.body.history),
    }
}

pub proof fn repoll_first_return<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: License<K, Q, V>, channels: Seq<m::Channel>, at: chunks::Cursor<State<Body<B, C, G, K, Q, V>>>,
    frozen: native::Frozen, stop: rows::Stopped, observation: rows::Observation, next: K,
)
    requires ({
        let s = at.state.local;
        let b = s.inner.body;
        let view = host::host_view(b.history);
        &&& at.remaining > 0 && s.inner.outstanding == Some(frozen)
        &&& !b.broken && b.held.is_none() && b.raw.held.is_none() && b.raw.problem.is_none()
        &&& outer(p.tape, view) == Some(aux::Action::Auxiliary(native::Request::Pending(
            frozen.call.action, frozen.call.observation.request,
        )))
        &&& permit(b.auxiliary, view, frozen.call.action, frozen.call.observation.request) == Some((next, stop))
        &&& eligible(frozen, s.last_sample, stop, observation)
    }),
    ensures ({
        let s = at.state.local;
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit);
        let after = chunks::advance(channels, z, at, 1);
        let b = after.state.local.inner.body;
        let reply = row::<Q, V>(frozen, observation);
        let journal = |u: State<Body<B, C, G, K, Q, V>>| u.inner.body.history;
        &&& (z.choose)(s) == Some(m::Command::Local) && after.remaining + 1 == at.remaining
        &&& cuts::scan(z, journal, channels, at) == (cuts::Cut { cursor: after, steps: 1, row: Some(reply) })
        &&& b.history == s.inner.body.history.push(reply) && b.auxiliary == next
        &&& reply.action == aux::Action::Auxiliary(native::Request::Pending(frozen.call.action, frozen.call.observation.request))
        &&& reply.reply.host == aux::Public::Auxiliary(native::Notice::Pending(observation))
        &&& reply.reply.environment == Seq::empty()
        &&& aux::project(b.history) == aux::project(s.inner.body.history)
        &&& b.raw == s.inner.body.raw && b.held == s.inner.body.held && b.packet_steps == s.inner.body.packet_steps
        &&& after.state.phases == at.state.phases
        &&& after.state.local.inner.outstanding == Some(frozen)
        &&& after.state.local.last_sample == Some(observation.sample)
        &&& (z.vote)(after.state.local) == (p.test)(p.tape, b.history)
    }),
{
    let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit);
    let after = chunks::advance(channels, z, at, 1);
    let history = at.state.local.inner.body.history;
    let out = after.state.local.inner.body.history;
    reveal_with_fuel(chunks::advance, 2);
    assert(out.len() == history.len() + 1);
    assert(out.last() == row::<Q, V>(frozen, observation));
    assert(out.drop_last() =~= history);
    reveal_with_fuel(cuts::scan, 1);
}

pub proof fn rejected_repoll_stops<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: License<K, Q, V>, s: State<Body<B, C, G, K, Q, V>>, frozen: native::Frozen,
)
    requires s.inner.outstanding == Some(frozen),
        outer(p.tape, host::host_view(s.inner.body.history)) == Some(aux::Action::Auxiliary(native::Request::Pending(
            frozen.call.action, frozen.call.observation.request,
        ))),
        repoll_at(p, outer, permit, s).is_none(),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit).choose)(s).is_none(),
{}

pub proof fn older_sample_is_not_eligible(frozen: native::Frozen, previous: u64,
    stop: rows::Stopped, observation: rows::Observation,
)
    requires observation.sample < previous,
    ensures !eligible(frozen, Some(previous), stop, observation),
{}

pub proof fn different_entry_is_not_eligible(frozen: native::Frozen, last: Option<u64>,
    stop: rows::Stopped, observation: rows::Observation,
)
    requires observation.entry != frozen.call.observation.entry,
    ensures !eligible(frozen, last, stop, observation),
{}

pub proof fn return_before_last_sample_stops<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: License<K, Q, V>, s: State<Body<B, C, G, K, Q, V>>, frozen: native::Frozen,
    last: u64, next: K, stop: rows::Stopped, observation: rows::Observation,
)
    requires s.inner.outstanding == Some(frozen), s.last_sample == Some(last),
        outer(p.tape, host::host_view(s.inner.body.history)) == Some(aux::Action::Packet(frozen.call.action)),
        finish(s.inner.body.auxiliary, host::host_view(s.inner.body.history), frozen.call.action,
            frozen.call.observation.request) == Some((next, stop, observation)),
        observation.returned matches Some(ret) && ret.after < last,
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit).choose)(s).is_none(),
{}

pub proof fn outer_stop<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: License<K, Q, V>, s: State<Body<B, C, G, K, Q, V>>,
)
    requires outer(p.tape, host::host_view(s.inner.body.history)).is_none(),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit).choose)(s).is_none(),
{
    native::outer_stop::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, limit_return(finish, s.last_sample), s.inner);
}

pub proof fn delegates_exactly<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: License<K, Q, V>, s: State<Body<B, C, G, K, Q, V>>, event: m::Event,
)
    requires repoll_at(p, outer, permit, s).is_none(),
    ensures ({
        let base = native::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, limit_return(finish, s.last_sample));
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit);
        &&& (z.choose)(s) == (base.choose)(s.inner)
        &&& (z.receive)(s, event).inner == (base.receive)(s.inner, event)
        &&& (z.vote)(s) == (base.vote)(s.inner)
        &&& (z.receive)(s, event).inner.outstanding.is_none() ==> (z.receive)(s, event).last_sample.is_none()
    }),
{}

} // verus!
