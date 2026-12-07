//! Lift independently authorized observations of an outstanding receive to the timed view.
use crate::{
    active_aux as active, auxiliary as aux, envelope as host, hybrid, machine as m,
    native_scored as native, packet_chunks as chunks, scored, timing_session as timing,
    typed_application as typed,
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, traffic, two};
use vstd::prelude::*;

verus! {

pub type Setup<P, B, C, G, K, Q, V, Z> = timing::Setup<P, B, C, G, K, Q, V, Z>;
pub type Session<B, C, G, K, Q, V> = timing::Session<B, C, G, K, Q, V>;

pub open spec fn underlying<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, s: Session<B, C, G, K, Q, V>,
) -> m::Driver<timing::Base<B, C, G, K, Q, V>> {
    let choice = timing::selected(p, s);
    active::driver::<D, _, _, _, _, _, _, _, _>(timing::scoped(p.native, choice),
        p.work, p.pace, timing::fixed(choice), p.enter, p.finish, p.poll)
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>,
) -> m::Driver<Session<B, C, G, K, Q, V>> {
    m::Driver {
        choose: |s: Session<B, C, G, K, Q, V>| if timing::coherent(s) {
            (underlying::<D, _, _, _, _, _, _, _, _>(p, s).choose)(s.base)
        } else { None },
        receive: |s: Session<B, C, G, K, Q, V>, event| if timing::coherent(s) {
            let z = underlying::<D, _, _, _, _, _, _, _, _>(p, s);
            timing::lift(s, (z.receive)(s.base, event), timing::selected(p, s),
                timing::timing_at::<D, _, _, _, _, _, _, _, _>(p, s, event))
        } else { s },
        vote: |s: Session<B, C, G, K, Q, V>| (p.test)(p.native.tape, s.journal),
    }
}

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat,
) -> typed::Experiment<Session<B, C, G, K, Q, V>, Z, timing::Action<Q>, timing::Public<V>, aux::Private> {
    typed::Experiment {
        roster, initial: timing::initial(body), fuel,
        driver: driver::<D, _, _, _, _, _, _, _, _>(p),
        journal: |s: Session<B, C, G, K, Q, V>| s.journal,
        policy: p.policy, test: p.test,
    }
}

pub proof fn delegates_to_timing<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, s: Session<B, C, G, K, Q, V>, event: m::Event,
)
    requires active::observe_at(timing::scoped(p.native, timing::selected(p, s)),
        timing::fixed(timing::selected(p, s)), s.base).is_none(),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p);
        let old = timing::driver::<D, _, _, _, _, _, _, _, _>(p);
        &&& (z.choose)(s) == (old.choose)(s)
        &&& (z.receive)(s, event) == (old.receive)(s, event)
        &&& (z.vote)(s) == (old.vote)(s)
    }),
{
    let choice = timing::selected(p, s);
    active::delegates_exactly::<D, _, _, _, _, _, _, _, _>(timing::scoped(p.native, choice), p.work, p.pace,
        timing::fixed(choice), p.enter, p.finish, p.poll, s.base, event);
}

pub proof fn active_observation_first_return<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, channels: Seq<m::Channel>,
    at: chunks::Cursor<Session<B, C, G, K, Q, V>>, q: Q, next: K, value: V,
)
    requires ({
        let s = at.state.local;
        let ask = Some(aux::Action::Auxiliary(native::Request::Observe(q)));
        &&& timing::coherent(s) && at.remaining > 0
        &&& timing::selected(p, s) == ask
        &&& active::observe_at(timing::scoped(p.native, ask), timing::fixed(ask), s.base) == Some((q, next, value))
    }),
    ensures ({
        let s = at.state.local;
        let b = s.base.inner.body;
        let z = driver::<D, _, _, _, _, _, _, _, _>(p);
        let after = chunks::advance(channels, z, at, 1);
        let base_row = scored::auxiliary_row(native::Request::Observe(q), native::Notice::Observed(value));
        let row = timing::enrich(base_row, None);
        let out = after.state.local;
        &&& (z.choose)(s) == Some(m::Command::Local) && after.remaining + 1 == at.remaining
        &&& after.state.phases == at.state.phases && timing::coherent(out)
        &&& out.journal == s.journal.push(row) && timing::original(row) == base_row
        &&& row.reply.environment == seq![] && row.reply.host.timing.is_none()
        &&& out.base.inner.body.auxiliary == next
        &&& out.base.inner.body.raw == b.raw && out.base.inner.body.held == b.held
        &&& out.base.inner.body.packet_steps == b.packet_steps
        &&& aux::project(out.base.inner.body.history) == aux::project(b.history)
        &&& out.base.inner.outstanding == s.base.inner.outstanding && out.base.last_sample == s.base.last_sample
        &&& (z.vote)(out) == (p.test)(p.native.tape, out.journal)
    }),
{
    let s = at.state.local;
    let z = driver::<D, _, _, _, _, _, _, _, _>(p);
    let after = chunks::advance(channels, z, at, 1);
    let ask = timing::selected(p, s);
    let base_at = chunks::Cursor {
        state: m::State { local: s.base, phases: at.state.phases }, remaining: at.remaining,
    };
    active::observation_first_return::<D, _, _, _, _, _, _, _, _>(
        timing::scoped(p.native, ask), p.work, p.pace, timing::fixed(ask),
        p.enter, p.finish, p.poll, channels, base_at, q, next, value);
    let base_row = active::row(q, value);
    assert(timing::timing_at::<D, _, _, _, _, _, _, _, _>(p, s, m::Event::Local).is_none());
    reveal_with_fuel(chunks::advance, 2);
    assert(after.state.local.base.inner.body.history == s.base.inner.body.history.push(base_row));
    assert(after.state.local.base.inner.body.history.drop_last() =~= s.base.inner.body.history);
    timing::strip_append(s.journal, base_row, None);
}

pub proof fn denied_observation_stops<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, s: Session<B, C, G, K, Q, V>, q: Q,
)
    requires s.base.inner.outstanding.is_some(),
        timing::selected(p, s) == Some(aux::Action::Auxiliary(native::Request::Observe(q))),
        !((p.native.authority)(s.base.inner.body.auxiliary, host::host_view(s.base.inner.body.history),
            native::Request::Observe(q)) matches Some((_, native::Notice::Observed(_)))),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p).choose)(s).is_none(),
{
    let ask = timing::selected(p, s);
    active::rejected_observation_stops::<D, _, _, _, _, _, _, _, _>(timing::scoped(p.native, ask),
        p.work, p.pace, timing::fixed(ask), p.enter, p.finish, p.poll, s.base, q);
}

pub proof fn packet_local_cut_is_original<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, channels: Seq<m::Channel>,
    at: chunks::Cursor<Session<B, C, G, K, Q, V>>,
)
    requires timing::selected(p, at.state.local) matches Some(aux::Action::Packet(_)),
        (timing::driver::<D, _, _, _, _, _, _, _, _>(p).choose)(at.state.local) == Some(m::Command::Local),
    ensures chunks::advance(channels, driver::<D, _, _, _, _, _, _, _, _>(p), at, 1)
        == chunks::advance(channels, timing::driver::<D, _, _, _, _, _, _, _, _>(p), at, 1),
{
    let choice = timing::selected(p, at.state.local);
    assert(active::observe_at(timing::scoped(p.native, choice), timing::fixed(choice), at.state.local.base).is_none());
    delegates_to_timing::<D, _, _, _, _, _, _, _, _>(p, at.state.local, m::Event::Local);
    reveal_with_fuel(chunks::advance, 2);
}

pub proof fn active_fee<N: noise::Primitives, D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: Setup<P, B, C, G, K, Q, V, Z>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, precision: nat, caps: Seq<nat>,
)
    requires two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(roster, seq![], driver::<D, _, _, _, _, _, _, _, _>(p),
            timing::initial(body), fuel, precision, caps),
    ensures ({
        let run = experiment::<D, _, _, _, _, _, _, _, _>(p, roster, body, fuel);
        let real_score = hybrid::score::<N, _>(roster, seq![], run.driver, run.initial, fuel, true);
        let ideal_score = hybrid::score::<N, _>(roster, seq![], run.driver, run.initial, fuel, false);
        traffic::dist(precision * real_score, precision * ideal_score) <=
            hybrid::sensitive::charges::<N, _>(roster, run.driver, run.initial, fuel, precision, caps)(seq![])
    }),
{
    let z = driver::<D, _, _, _, _, _, _, _, _>(p);
    hybrid::sensitive::telescope::<N, _>(roster, seq![], z, timing::initial(body), fuel, precision, caps);
}

} // verus!
