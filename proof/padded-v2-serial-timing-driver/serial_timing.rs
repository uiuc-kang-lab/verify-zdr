//! Bind qualified serial callback cuts to the timing-aware packet experiment.
use crate::{auxiliary as aux, causal, envelope as host, hybrid, machine as m, native_scored as native,
    repoll, rows, serial, timing_session as timing, typed_application as typed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub struct Operation { pub action: causal::Action, pub request: rows::Request }
pub type Token = serial::Token<nat, Operation>;
pub type Gate = serial::State<nat, Operation, rows::Observation>;

pub enum Failure { Failed, Interrupted, TimedOut }

pub enum Grant {
    Ordinary,
    Enter(Token, rows::Observation),
    Repoll(Token, rows::Observation),
    Return(Token, rows::Observation),
    Terminal(Token, Failure),
}

pub struct State<S> { pub timed: S, pub gate: Gate }
pub type Session<B, C, G, K, Q, V> = State<timing::Session<B, C, G, K, Q, V>>;
pub type Source<Q, V> = spec_fn(Gate, host::HostView<timing::Action<Q>, timing::Public<V>>) -> Option<Grant>;

pub enum Plan { Ordinary, Physical(Gate), Retire(Gate), Stop }

pub open spec fn outcome(failure: Failure) -> serial::Outcome<rows::Observation> {
    match failure {
        Failure::Failed => serial::Outcome::Failed,
        Failure::Interrupted => serial::Outcome::Interrupted,
        Failure::TimedOut => serial::Outcome::TimedOut,
    }
}

pub open spec fn owns(frozen: native::Frozen, token: Token) -> bool {
    token.original.action == frozen.call.action && token.original.request == frozen.call.observation.request
}

pub open spec fn later_native_request(gate: Gate, token: Token) -> bool {
    gate.completed.len() == 0 || gate.completed.last().token.original.request.ordinal < token.original.request.ordinal
}

pub open spec fn ordered_native_requests(gate: Gate) -> bool {
    &&& forall|i: int| 0 < i < gate.completed.len() ==>
        gate.completed[i - 1].token.original.request.ordinal < (#[trigger] gate.completed[i]).token.original.request.ordinal
    &&& gate.pending matches Some(token) ==> later_native_request(gate, token)
}

proof fn commit_preserves_native_order(gate: Gate, token: Token, result: serial::Outcome<rows::Observation>)
    requires ordered_native_requests(gate), gate.mode == serial::Mode::Open, gate.pending == Some(token),
    ensures ordered_native_requests(serial::step(gate, serial::Input::Commit(token, result), true)),
{
    let next = serial::step(gate, serial::Input::Commit(token, result), true);
    assert forall|i: int| 0 < i < next.completed.len() implies
        next.completed[i - 1].token.original.request.ordinal < (#[trigger] next.completed[i]).token.original.request.ordinal by {
        if i == gate.completed.len() {
            assert(next.completed[i].token == token);
            assert(next.completed[i - 1] == gate.completed.last());
        } else {
            assert(next.completed[i] == gate.completed[i] && next.completed[i - 1] == gate.completed[i - 1]);
        }
    }
}

pub open spec fn plan<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>, s: Session<B, C, G, K, Q, V>,
) -> Plan {
    let gate = s.gate;
    let at = s.timed;
    let action = timing::selected(p, at);
    let native_setup = timing::scoped(p.native, action);
    let outer = timing::fixed(action);
    let base = at.base;
    if gate.mode != serial::Mode::Open || !timing::coherent(at) || action.is_none() {
        Plan::Stop
    } else {
        match source(gate, host::host_view(at.journal)) {
            Some(Grant::Ordinary) if gate.pending.is_none() && base.inner.outstanding.is_none()
                && !(action matches Some(aux::Action::Auxiliary(native::Request::Pending(..))))
                && !(action matches Some(aux::Action::Packet(packet)) && packet.choice is Receive) => Plan::Ordinary,
            Some(Grant::Enter(token, observation)) if gate.pending.is_none() && base.inner.outstanding.is_none()
                && token == serial::original(gate, token.original)
                && token.address == token.original.request.address && later_native_request(gate, token) => {
                match native::plan::<D, _, _, _, _, _, _, _, _>(native_setup, p.work, p.pace, outer, p.enter,
                    repoll::limit_return(p.finish, base.last_sample), base.inner) {
                    native::Plan::Pending(frozen, _) if owns(frozen, token) && frozen.call.observation == observation =>
                        Plan::Physical(serial::step(gate, serial::Input::Admit(token.address, token.original), true)),
                    _ => Plan::Stop,
                }
            },
            Some(Grant::Repoll(token, observation)) if gate.pending == Some(token)
                && (base.inner.outstanding matches Some(frozen) && owns(frozen, token)) => {
                match repoll::repoll_at(native_setup, outer, p.poll, base) {
                    Some((_, seen)) if seen == observation => Plan::Physical(gate),
                    _ => Plan::Stop,
                }
            },
            Some(Grant::Return(token, observation)) if gate.pending == Some(token)
                && (base.inner.outstanding matches Some(frozen) && owns(frozen, token)) => {
                let body = base.inner.body;
                let finish = repoll::limit_return(p.finish, base.last_sample);
                let call = token.original;
                match (native::plan::<D, _, _, _, _, _, _, _, _>(native_setup, p.work, p.pace, outer, p.enter, finish, base.inner),
                       finish(body.auxiliary, host::host_view(body.history), call.action, call.request)) {
                    (native::Plan::Return(frozen, next), Some((state, _, seen)))
                        if owns(frozen, token) && next == state && seen == observation =>
                        Plan::Physical(serial::step(gate, serial::Input::Commit(token, serial::Outcome::Success(seen)), true)),
                    _ => Plan::Stop,
                }
            },
            Some(Grant::Terminal(token, failure)) if gate.pending == Some(token)
                && (base.inner.outstanding matches Some(frozen) && owns(frozen, token)) =>
                Plan::Retire(serial::step(gate, serial::Input::Commit(token, outcome(failure)), true)),
            _ => Plan::Stop,
        }
    }
}

pub open spec fn driver<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>,
) -> m::Driver<Session<B, C, G, K, Q, V>> {
    let original = timing::driver::<D, _, _, _, _, _, _, _, _>(p);
    m::Driver {
        choose: |s: Session<B, C, G, K, Q, V>| match plan::<D, _, _, _, _, _, _, _, _>(p, source, s) {
            Plan::Ordinary => (original.choose)(s.timed),
            Plan::Physical(_) if (original.choose)(s.timed) == Some(m::Command::Local) => Some(m::Command::Local),
            Plan::Retire(_) => Some(m::Command::Local),
            _ => None,
        },
        receive: |s: Session<B, C, G, K, Q, V>, event| match plan::<D, _, _, _, _, _, _, _, _>(p, source, s) {
            Plan::Ordinary => State { timed: (original.receive)(s.timed, event), ..s },
            Plan::Physical(gate) if event is Local && (original.choose)(s.timed) == Some(m::Command::Local) =>
                State { timed: (original.receive)(s.timed, event), gate },
            Plan::Retire(gate) if event is Local => State { gate, ..s },
            _ => s,
        },
        vote: |s: Session<B, C, G, K, Q, V>| (original.vote)(s.timed),
    }
}

pub open spec fn stop<S>(s: State<S>) -> State<S> {
    State { gate: serial::step(s.gate, serial::Input::Stop, false), ..s }
}

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
) -> typed::Experiment<Session<B, C, G, K, Q, V>, Z, timing::Action<Q>, timing::Public<V>, aux::Private> {
    typed::Experiment {
        roster, fuel,
        initial: State { timed: timing::initial(body), gate: serial::initial(epoch, address) },
        driver: driver::<D, _, _, _, _, _, _, _, _>(p, source),
        journal: |s: Session<B, C, G, K, Q, V>| s.timed.journal,
        policy: p.policy, test: p.test,
    }
}

pub proof fn physical_projects<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>,
    channels: Seq<m::Channel>, s: m::State<Session<B, C, G, K, Q, V>>, gate: Gate,
)
    requires plan::<D, _, _, _, _, _, _, _, _>(p, source, s.local) == Plan::Physical(gate),
        (timing::driver::<D, _, _, _, _, _, _, _, _>(p).choose)(s.local.timed) == Some(m::Command::Local),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, source);
        let base = timing::driver::<D, _, _, _, _, _, _, _, _>(p);
        let projected = m::State { local: s.local.timed, phases: s.phases };
        let next = m::step(channels, z, s, m::Command::Local);
        let after = m::step(channels, base, projected, m::Command::Local);
        &&& (z.choose)(s.local) == Some(m::Command::Local)
        &&& next.local.timed == after.local && next.phases == after.phases && next.local.gate == gate
        &&& (z.vote)(next.local) == (base.vote)(after.local)
    }),
{}

pub proof fn terminal_prevents_resume<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>,
    s: Session<B, C, G, K, Q, V>, event: m::Event,
)
    requires s.gate.mode != serial::Mode::Open,
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, source);
        &&& (z.choose)(s).is_none() && (z.receive)(s, event) == s
    }),
{}

pub proof fn stop_keeps_score<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>,
    channels: Seq<m::Channel>, s: m::State<Session<B, C, G, K, Q, V>>, fuel: nat,
)
    requires timing::selected(p, s.local.timed).is_none(),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, source);
        let halted = stop(s.local);
        &&& m::run(channels, z, s, fuel) == s.local
        &&& m::run(channels, z, m::State { local: halted, ..s }, fuel) == halted
        &&& halted.timed == s.local.timed && serial::reached(halted.gate) == serial::reached(s.local.gate)
        &&& (z.vote)(halted) == (z.vote)(s.local)
        &&& halted.gate.mode != serial::Mode::Open
    }),
{
    reveal_with_fuel(m::run, 1);
}

pub proof fn failure_is_silent_and_terminal<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>,
    channels: Seq<m::Channel>, s: m::State<Session<B, C, G, K, Q, V>>,
    token: Token, failure: Failure, fuel: nat,
)
    requires ({
        let at = s.local.timed;
        &&& fuel > 0 && s.local.gate.mode == serial::Mode::Open && timing::coherent(at)
        &&& timing::selected(p, at).is_some() && s.local.gate.pending == Some(token)
        &&& (at.base.inner.outstanding matches Some(frozen) && owns(frozen, token))
        &&& source(s.local.gate, host::host_view(at.journal)) == Some(Grant::Terminal(token, failure))
    }),
    ensures ({
        let z = driver::<D, _, _, _, _, _, _, _, _>(p, source);
        let after = m::step(channels, z, s, m::Command::Local);
        &&& (z.choose)(s.local) == Some(m::Command::Local)
        &&& after.local.timed == s.local.timed && after.phases == s.phases
        &&& after.local.gate.mode == serial::Mode::Retired && after.local.gate.pending.is_none()
        &&& after.local.gate.completed == s.local.gate.completed.push(serial::Completed { token, outcome: outcome(failure) })
        &&& ordered_native_requests(s.local.gate) ==> ordered_native_requests(after.local.gate)
        &&& (z.choose)(after.local).is_none()
        &&& m::run(channels, z, s, fuel) == after.local
        &&& (z.vote)(after.local) == (z.vote)(s.local)
    }),
{
    if ordered_native_requests(s.local.gate) {
        commit_preserves_native_order(s.local.gate, token, outcome(failure));
    }
    reveal_with_fuel(m::run, 2);
}

pub proof fn cannot_admit_during_pending<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>,
    s: Session<B, C, G, K, Q, V>, token: Token, observation: rows::Observation,
)
    requires s.gate.pending.is_some(), source(s.gate, host::host_view(s.timed.journal)) == Some(Grant::Enter(token, observation)),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, source).choose)(s).is_none(),
{}

pub proof fn admission_keeps_original_token<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>, s: Session<B, C, G, K, Q, V>,
    token: Token, observation: rows::Observation, next: Gate,
)
    requires source(s.gate, host::host_view(s.timed.journal)) == Some(Grant::Enter(token, observation)),
        plan::<D, _, _, _, _, _, _, _, _>(p, source, s) == Plan::Physical(next),
    ensures next.pending == Some(token), next.completed == s.gate.completed,
        next.epoch == s.gate.epoch, next.address == s.gate.address,
        token.ordinal == s.gate.completed.len(), token.address == token.original.request.address,
        later_native_request(s.gate, token),
        ordered_native_requests(s.gate) ==> ordered_native_requests(next),
{}

pub proof fn old_native_request_cannot_enter<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>,
    s: Session<B, C, G, K, Q, V>, token: Token, observation: rows::Observation,
)
    requires !later_native_request(s.gate, token),
        source(s.gate, host::host_view(s.timed.journal)) == Some(Grant::Enter(token, observation)),
    ensures (driver::<D, _, _, _, _, _, _, _, _>(p, source).choose)(s).is_none(),
{}

pub proof fn repoll_keeps_original_token<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>, s: Session<B, C, G, K, Q, V>,
    token: Token, observation: rows::Observation, next: Gate,
)
    requires source(s.gate, host::host_view(s.timed.journal)) == Some(Grant::Repoll(token, observation)),
        plan::<D, _, _, _, _, _, _, _, _>(p, source, s) == Plan::Physical(next),
    ensures next == s.gate, next.pending == Some(token),
{}

pub proof fn return_commits_original_token<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: Source<Q, V>, s: Session<B, C, G, K, Q, V>,
    token: Token, observation: rows::Observation, next: Gate,
)
    requires source(s.gate, host::host_view(s.timed.journal)) == Some(Grant::Return(token, observation)),
        plan::<D, _, _, _, _, _, _, _, _>(p, source, s) == Plan::Physical(next),
    ensures s.gate.pending == Some(token), next.pending.is_none(), next.mode == serial::Mode::Open,
        next.completed == s.gate.completed.push(serial::Completed { token, outcome: serial::Outcome::Success(observation) }),
        ordered_native_requests(s.gate) ==> ordered_native_requests(next),
{
    if ordered_native_requests(s.gate) {
        commit_preserves_native_order(s.gate, token, serial::Outcome::Success(observation));
    }
}

} // verus!
