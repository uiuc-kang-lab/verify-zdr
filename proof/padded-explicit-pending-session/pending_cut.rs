//! An authorized journal cut for one still-held raw invocation.
use crate::{auxiliary as aux, causal, envelope as host, held, machine as m, ordinary,
    packet_chunks as chunks, raw_history as raw, scored, session};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub enum Request<Q> { Observe(Q), Pending(causal::Action) }
pub enum Notice<V> { Observed(V), Pending }
pub enum PaceDecision<Q> { Resume, Observe(Q), Pending, Stop }

pub type View<Q, V> = aux::View<Request<Q>, Notice<V>>;
pub type Body<B, C, G, K, Q, V> = scored::State<B, C, G, K, Request<Q>, Notice<V>>;
pub type Setup<P, B, C, G, K, Q, V, Seed> = scored::Setup<P, B, C, G, K, Request<Q>, Notice<V>, Seed>;
pub type Source<K, Q, V> = spec_fn(K, View<Q, V>, causal::Action) -> Option<K>;
pub type Pace<Seed, Q, V> = spec_fn(Seed, causal::Action, View<Q, V>) -> PaceDecision<Q>;
pub type Work<Seed, Q, V> = session::Work<Seed, Request<Q>, Notice<V>>;

pub open spec fn configure<P: Primitives, B, C, G, K, Q, V, Seed>(
    p: Setup<P, B, C, G, K, Q, V, Seed>, permit: Source<K, Q, V>,
) -> Setup<P, B, C, G, K, Q, V, Seed> {
    scored::Setup {
        policy: |tape, view| match (p.policy)(tape, view) {
            Some(aux::Action::Auxiliary(Request::Pending(_))) => None,
            other => other,
        },
        authority: |state, view, request| match request {
            Request::Pending(action) => match permit(state, view, action) {
                Some(next) => Some((next, Notice::Pending)),
                None => None,
            },
            Request::Observe(_) => match (p.authority)(state, view, request) {
                Some((next, Notice::Observed(value))) => Some((next, Notice::Observed(value))),
                _ => None,
            },
        },
        ..p
    }
}

pub open spec fn pacing<Seed, Q, V>(pace: Pace<Seed, Q, V>) -> held::Pace<Seed, Request<Q>, Notice<V>> {
    |tape, action, view| match pace(tape, action, view) {
        PaceDecision::Resume => held::Decision::Resume,
        PaceDecision::Observe(q) => held::Decision::Observe(Request::Observe(q)),
        PaceDecision::Pending => held::Decision::Observe(Request::Pending(action)),
        PaceDecision::Stop => held::Decision::Stop,
    }
}

pub open spec fn turn_action(turn: ordinary::Turn) -> causal::Action {
    causal::Action { signal: turn.signal, choice: raw::Choice::Original(turn.act) }
}

pub open spec fn blocked<B, C, G, K, Q, V, Seed>(
    pace: Pace<Seed, Q, V>, tape: Seed, s: Body<B, C, G, K, Q, V>,
) -> bool {
    match held::decision(pacing(pace), tape, s) {
        held::Decision::Observe(Request::Pending(action)) =>
            s.raw.problem.is_some() || !(s.raw.held matches Some(turn) && turn_action(turn) == action),
        _ => false,
    }
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    p: Setup<P, B, C, G, K, Q, V, Seed>, permit: Source<K, Q, V>, work: Work<Seed, Q, V>,
    pace: Pace<Seed, Q, V>,
) -> m::Driver<Body<B, C, G, K, Q, V>> {
    let paced = session::driver::<D, _, _, _, _, _, _, _, _>(configure(p, permit), work, Some(pacing(pace)));
    m::Driver {
        choose: |s| if blocked(pace, p.tape, s) { None } else { (paced.choose)(s) },
        receive: |s, event| if blocked(pace, p.tape, s) { s } else { (paced.receive)(s, event) },
        vote: paced.vote,
    }
}

pub open spec fn pending_row<Q, V>(action: causal::Action) -> aux::Round<Request<Q>, Notice<V>> {
    scored::auxiliary_row(Request::Pending(action), Notice::Pending)
}

pub proof fn pending_cut<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    channels: Seq<m::Channel>, p: Setup<P, B, C, G, K, Q, V, Seed>, permit: Source<K, Q, V>,
    work: Work<Seed, Q, V>, pace: Pace<Seed, Q, V>, at: chunks::Cursor<Body<B, C, G, K, Q, V>>,
    turn: ordinary::Turn, authority_after: K,
)
    requires ({
        let s = at.state.local;
        let action = turn_action(turn);
        let view = host::host_view(s.history);
        &&& at.remaining > 0 && !s.broken
        &&& s.held == Some(action) && s.raw.held == Some(turn)
        &&& s.raw.problem.is_none()
        &&& pace(p.tape, action, view) == PaceDecision::Pending
        &&& permit(s.auxiliary, view, action) == Some(authority_after)
    }),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, permit, work, pace);
        let after = chunks::advance(channels, z, at, 1);
        let action = turn_action(turn);
        let row = pending_row::<Q, V>(action);
        &&& (z.choose)(at.state.local) == Some(m::Command::Local)
        &&& after.remaining + 1 == at.remaining
        &&& after.state.local.history == at.state.local.history.push(row)
        &&& forall|i: nat| i < 1 ==> (#[trigger] chunks::advance(channels, z, at, i)).state.local.history == at.state.local.history
        &&& row.action == aux::Action::Auxiliary(Request::Pending(action))
        &&& row.reply.host == aux::Public::Auxiliary(Notice::Pending)
        &&& row.reply.environment == Seq::empty()
        &&& aux::project(after.state.local.history) == aux::project(at.state.local.history)
        &&& after.state.local.held == Some(action) && after.state.local.raw.held == Some(turn)
        &&& after.state.local.auxiliary == authority_after
        &&& scored::project(after.state) == scored::project(at.state)
        &&& after.state.local.packet_steps == at.state.local.packet_steps
        &&& (z.vote)(after.state.local) == (p.test)(p.tape, after.state.local.history)
    }),
{
    let configured = configure(p, permit);
    let controlled = pacing(pace);
    let request = Request::Pending(turn_action(turn));
    held::held_observation::<D, _, _, _, _, _, _, _, _>(channels, configured, controlled,
        at.state, request, authority_after, Notice::Pending);
    session::base_step::<D, _, _, _, _, _, _, _, _>(channels, configured, work, Some(controlled),
        at.state, m::Command::Local);
    reveal_with_fuel(chunks::advance, 2);
}

pub proof fn raw_hold_without_license_stops<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    p: Setup<P, B, C, G, K, Q, V, Seed>, permit: Source<K, Q, V>, work: Work<Seed, Q, V>,
    pace: Pace<Seed, Q, V>, s: Body<B, C, G, K, Q, V>, action: causal::Action,
)
    requires !s.broken, s.held == Some(action),
        pace(p.tape, action, host::host_view(s.history)) == PaceDecision::Pending,
        permit(s.auxiliary, host::host_view(s.history), action).is_none(),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, permit, work, pace).choose)(s).is_none(),
{}

pub proof fn license_without_matching_raw_hold_stops<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    p: Setup<P, B, C, G, K, Q, V, Seed>, permit: Source<K, Q, V>, work: Work<Seed, Q, V>,
    pace: Pace<Seed, Q, V>, s: Body<B, C, G, K, Q, V>, action: causal::Action,
)
    requires !s.broken, s.held == Some(action),
        pace(p.tape, action, host::host_view(s.history)) == PaceDecision::Pending,
        !(s.raw.held matches Some(turn) && turn_action(turn) == action),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, permit, work, pace).choose)(s).is_none(),
{}

pub proof fn fresh_policy_cannot_mint_pending<D: Hash, P: Primitives, B, C, G, K, Q, V, Seed>(
    p: Setup<P, B, C, G, K, Q, V, Seed>, permit: Source<K, Q, V>, work: Work<Seed, Q, V>,
    pace: Pace<Seed, Q, V>, s: Body<B, C, G, K, Q, V>, action: causal::Action,
)
    requires !s.broken, s.held.is_none(),
        (p.policy)(p.tape, host::host_view(s.history)) == Some(aux::Action::Auxiliary(Request::Pending(action))),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, permit, work, pace).choose)(s).is_none(),
{}

} // verus!
