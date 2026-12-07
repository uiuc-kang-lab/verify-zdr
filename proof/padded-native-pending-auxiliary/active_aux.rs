//! Authorized ordinary observations while a physical receive is still in custody.
use crate::{auxiliary as aux, envelope as host, machine as m, native_scored as native,
    packet_chunks as chunks, repoll, scored, session_application as cuts};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub type State<B, C, G, K, Q, V> = repoll::State<native::Body<B, C, G, K, Q, V>>;

pub open spec fn observe_at<P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, outer: native::Policy<Z, Q, V>, s: State<B, C, G, K, Q, V>,
) -> Option<(Q, K, V)> {
    let body = s.inner.body;
    let view = host::host_view(body.history);
    if s.inner.outstanding.is_some() && !body.broken && body.held.is_none()
        && body.raw.held.is_none() && body.raw.problem.is_none() {
        match outer(p.tape, view) {
            Some(aux::Action::Auxiliary(native::Request::Observe(request))) =>
                match (native::normal(p).authority)(body.auxiliary, view, native::Request::Observe(request)) {
                    Some((next, native::Notice::Observed(value))) => Some((request, next, value)),
                    _ => None,
                },
            _ => None,
        }
    } else { None }
}

pub open spec fn row<Q, V>(request: Q, value: V) -> aux::Round<native::Request<Q>, native::Notice<V>> {
    scored::auxiliary_row(native::Request::Observe(request), native::Notice::Observed(value))
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: repoll::License<K, Q, V>,
) -> m::Driver<State<B, C, G, K, Q, V>> {
    let base = repoll::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit);
    m::Driver {
        choose: |s| if observe_at(p, outer, s).is_some() { Some(m::Command::Local) } else { (base.choose)(s) },
        receive: |s: State<B, C, G, K, Q, V>, event| match observe_at(p, outer, s) {
            Some((request, next, value)) if event is Local => {
                let body = scored::State {
                    auxiliary: next, history: s.inner.body.history.push(row(request, value)), ..s.inner.body
                };
                repoll::State { inner: native::State { body, ..s.inner }, ..s }
            },
            Some(_) => s,
            None => (base.receive)(s, event),
        },
        vote: base.vote,
    }
}

pub proof fn observation_first_return<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: repoll::License<K, Q, V>, channels: Seq<m::Channel>, at: chunks::Cursor<State<B, C, G, K, Q, V>>,
    request: Q, next: K, value: V,
)
    requires at.remaining > 0, observe_at(p, outer, at.state.local) == Some((request, next, value)),
    ensures ({
        let s = at.state.local;
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit);
        let after = chunks::advance(channels, z, at, 1);
        let body = after.state.local.inner.body;
        let reply = row(request, value);
        let journal = |u: State<B, C, G, K, Q, V>| u.inner.body.history;
        &&& s.inner.outstanding.is_some()
        &&& outer(p.tape, host::host_view(s.inner.body.history)) == Some(reply.action)
        &&& (native::normal(p).authority)(s.inner.body.auxiliary, host::host_view(s.inner.body.history),
            native::Request::Observe(request)) == Some((next, native::Notice::Observed(value)))
        &&& (z.choose)(s) == Some(m::Command::Local) && after.remaining + 1 == at.remaining
        &&& cuts::scan(z, journal, channels, at) == (cuts::Cut { cursor: after, steps: 1, row: Some(reply) })
        &&& body.history == s.inner.body.history.push(reply) && body.auxiliary == next
        &&& reply.action == aux::Action::Auxiliary(native::Request::Observe(request))
        &&& reply.reply.host == aux::Public::Auxiliary(native::Notice::Observed(value))
        &&& reply.reply.environment == Seq::empty()
        &&& aux::project(body.history) == aux::project(s.inner.body.history)
        &&& body.raw == s.inner.body.raw && body.held == s.inner.body.held
        &&& body.packet_steps == s.inner.body.packet_steps && after.state.phases == at.state.phases
        &&& after.state.local.inner.outstanding == s.inner.outstanding
        &&& after.state.local.last_sample == s.last_sample
        &&& (z.vote)(after.state.local) == (p.test)(p.tape, body.history)
    }),
{
    let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit);
    let after = chunks::advance(channels, z, at, 1);
    let history = at.state.local.inner.body.history;
    let out = after.state.local.inner.body.history;
    reveal_with_fuel(chunks::advance, 2);
    assert(out.len() == history.len() + 1);
    assert(out.last() == row(request, value));
    assert(out.drop_last() =~= history);
    reveal_with_fuel(cuts::scan, 1);
}

pub proof fn rejected_observation_stops<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: repoll::License<K, Q, V>, s: State<B, C, G, K, Q, V>, request: Q,
)
    requires s.inner.outstanding.is_some(),
        outer(p.tape, host::host_view(s.inner.body.history)) == Some(aux::Action::Auxiliary(native::Request::Observe(request))),
        !( (p.authority)(s.inner.body.auxiliary, host::host_view(s.inner.body.history), native::Request::Observe(request))
            matches Some((_, native::Notice::Observed(_))) ),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit).choose)(s).is_none(),
{}

pub proof fn outer_stop<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: repoll::License<K, Q, V>, s: State<B, C, G, K, Q, V>,
)
    requires outer(p.tape, host::host_view(s.inner.body.history)).is_none(),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit).choose)(s).is_none(),
{
    repoll::outer_stop::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit, s);
}

pub proof fn delegates_exactly<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: repoll::License<K, Q, V>, s: State<B, C, G, K, Q, V>, event: m::Event,
)
    requires observe_at(p, outer, s).is_none(),
    ensures ({
        let base = repoll::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit);
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit);
        &&& (z.choose)(s) == (base.choose)(s)
        &&& (z.receive)(s, event) == (base.receive)(s, event)
        &&& z.vote == base.vote
    }),
{}

pub proof fn resumes_frozen_receive<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>, pace: native::Pace<Z, Q, V>,
    outer: native::Policy<Z, Q, V>, enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    permit: repoll::License<K, Q, V>, s: State<B, C, G, K, Q, V>, frozen: native::Frozen, event: m::Event,
)
    requires s.inner.outstanding == Some(frozen),
        outer(p.tape, host::host_view(s.inner.body.history)) == Some(aux::Action::Packet(frozen.call.action)),
    ensures ({
        let base = native::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter,
            repoll::limit_return(finish, s.last_sample));
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit);
        &&& (z.choose)(s) == (base.choose)(s.inner)
        &&& (z.receive)(s, event).inner == (base.receive)(s.inner, event)
        &&& (z.receive)(s, event).inner.outstanding.is_none() ==> (z.receive)(s, event).last_sample.is_none()
    }),
{
    delegates_exactly::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit, s, event);
    repoll::delegates_exactly::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, permit, s, event);
}

} // verus!
