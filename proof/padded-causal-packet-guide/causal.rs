//! Recover a complete host round from the actual raw packet driver's history.
use crate::{
    deterministic as det, envelope as host, joint, machine as m, ordinary, packet_chunks as chunks,
    raw_driver as raw, raw_history as h,
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub struct Action {
    pub signal: joint::Bytes,
    pub choice: h::Choice,
}

pub type Original<B, C, G> = ordinary::State<B, C, G>;
pub type Cursor<B, C, G> = chunks::Cursor<Original<B, C, G>>;

pub enum Public {
    Observed(raw::Visible),
    Unavailable,
}

pub type Reply = host::Reply<Public, Seq<joint::PrivateReply>>;
pub type History = host::History<Action, Public, Seq<joint::PrivateReply>>;
pub type Policy<Seed> = host::Policy<Seed, Action, Public>;
pub type Test<Seed> = host::Test<Seed, Action, Public, Seq<joint::PrivateReply>>;

pub open spec fn selected<P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    s: Original<B, C, G>) -> Option<Action>
{
    match ordinary::choice(p, s) {
        Some((_, signal, choice)) => Some(Action { signal, choice }),
        None => None,
    }
}

pub proof fn selected_host<P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    s: Original<B, C, G>, action: Action)
    requires ordinary::coherent(p, s), selected(p, s) == Some(action),
    ensures (p.observer.host)(raw::public(joint::host_history(s.history)), action.signal).0
        == action.choice,
{
    if s.held.is_some() {
        let q = s.held.unwrap();
        assert(h::turn(raw::lift(p.observer), s.history).0
            == Some((q.input, q.signal, h::Choice::Original(q.act))));
    }
}

pub struct Cut<B, C, G> {
    pub cursor: Cursor<B, C, G>,
    pub steps: nat,
    pub row: Option<joint::Round<h::Event>>,
}

pub open spec fn appended(old: h::Full, seen: h::Full, signal: joint::Bytes) -> Option<joint::Round<h::Event>> {
    let row = seen.last();
    if seen == old.push(row) && row.signal == signal { Some(row) } else { None }
}

pub proof fn check_append(old: h::Full, seen: h::Full, signal: joint::Bytes)
    ensures appended(old, seen, signal) matches Some(row) ==> seen == old.push(row) && row.signal == signal,
{}

proof fn selected_command<D: Hash, P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    s: Original<B, C, G>)
    ensures selected(p, s).is_some() == (ordinary::driver::<D, _, _, _, _>(p).choose)(s).is_some(),
{}

proof fn first_step<S>(cs: Seq<m::Channel>, driver: m::Driver<S>, at: chunks::Cursor<S>, k: nat)
    requires at.remaining > 0, (driver.choose)(at.state.local).is_some(),
    ensures ({
        let after = chunks::advance(cs, driver, at, 1);
        &&& after.remaining + 1 == at.remaining
        &&& chunks::advance(cs, driver, at, 1 + k) == chunks::advance(cs, driver, after, k)
    }),
{
    reveal_with_fuel(chunks::advance, 2);
}

// Advance only on the original driver's commands. The first history append is
// the only candidate reply, and it must belong to this exact held decision.
// When the original machine cannot produce that reply, preserve the reached
// cursor and leave the row unavailable.
pub open spec fn follow<D: Hash, P: Primitives, B, C, G>(cs: Seq<m::Channel>,
    p: ordinary::Setup<P, B, C, G>, at: Cursor<B, C, G>, action: Action) -> Cut<B, C, G>
    decreases at.remaining,
{
    if at.remaining == 0 || selected(p, at.state.local) != Some(action) {
        Cut { cursor: at, steps: 0, row: None }
    } else {
        let driver = ordinary::driver::<D, _, _, _, _>(p);
        let after = chunks::advance(cs, driver, at, 1);
        if after.remaining >= at.remaining {
            Cut { cursor: at, steps: 0, row: None }
        } else {
            let old = at.state.local.history;
            let seen = after.state.local.history;
            if seen == old {
                let next = follow::<D, _, _, _, _>(cs, p, after, action);
                Cut { steps: 1 + next.steps, ..next }
            } else {
                Cut { cursor: after, steps: 1, row: appended(old, seen, action.signal) }
            }
        }
    }
}

pub proof fn refuses_changed_action<D: Hash, P: Primitives, B, C, G>(cs: Seq<m::Channel>,
    p: ordinary::Setup<P, B, C, G>, at: Cursor<B, C, G>, action: Action)
    requires selected(p, at.state.local) != Some(action),
    ensures follow::<D, _, _, _, _>(cs, p, at, action) == (Cut { cursor: at, steps: 0, row: None }),
{}

pub proof fn reached<D: Hash, P: Primitives, B, C, G>(cs: Seq<m::Channel>,
    p: ordinary::Setup<P, B, C, G>, at: Cursor<B, C, G>, action: Action)
    ensures ({
        let driver = ordinary::driver::<D, _, _, _, _>(p);
        let cut = follow::<D, _, _, _, _>(cs, p, at, action);
        &&& cut.cursor == chunks::advance(cs, driver, at, cut.steps)
        &&& cut.cursor.remaining + cut.steps == at.remaining
        &&& cut.row matches Some(row) ==> cut.steps > 0
            && cut.cursor.state.local.history == at.state.local.history.push(row)
            && row.signal == action.signal
        &&& forall|i: nat| i < cut.steps ==> ({
            let before = #[trigger] chunks::advance(cs, driver, at, i);
            before.state.local.history == at.state.local.history
                && selected(p, before.state.local) == Some(action)
        })
    }),
    decreases at.remaining,
{
    hide(ordinary::choice);
    hide(ordinary::driver);
    let driver = ordinary::driver::<D, _, _, _, _>(p);
    if at.remaining > 0 && selected(p, at.state.local) == Some(action) {
        selected_command::<D, _, _, _, _>(p, at.state.local);
        first_step(cs, driver, at, 0);
        let after = chunks::advance(cs, driver, at, 1);
        if after.remaining < at.remaining {
            let old = at.state.local.history;
            if after.state.local.history == old {
                reached::<D, _, _, _, _>(cs, p, after, action);
                let cut = follow::<D, _, _, _, _>(cs, p, after, action);
                first_step(cs, driver, at, cut.steps);
                assert forall|i: nat| i < 1 + cut.steps implies ({
                    let before = #[trigger] chunks::advance(cs, driver, at, i);
                    before.state.local.history == old && selected(p, before.state.local) == Some(action)
                }) by {
                    if i > 0 {
                        let j = (i - 1) as nat;
                        first_step(cs, driver, at, j);
                        assert(chunks::advance(cs, driver, at, i) == chunks::advance(cs, driver, after, j));
                    }
                }
            } else {
                check_append(old, after.state.local.history, action.signal);
                assert(chunks::advance(cs, driver, at, 0) == at);
            }
        }
    }
}

pub open spec fn reply(row: Option<joint::Round<h::Event>>) -> Reply {
    match row {
        Some(observed) => host::Reply {
            host: Public::Observed(raw::event(observed.public)), environment: observed.private,
        },
        None => host::Reply { host: Public::Unavailable, environment: seq![] },
    }
}

pub proof fn preserve_row(row: joint::Round<h::Event>)
    ensures reply(Some(row)).host == Public::Observed(raw::event(row.public)),
        reply(Some(row)).environment == row.private,
{}

pub type Round = host::Round<Action, Public, Seq<joint::PrivateReply>>;
pub type Observation = joint::Round<raw::Visible>;

pub open spec fn external_row(r: Round) -> Option<Observation> {
    match r.reply.host {
        Public::Observed(event) => Some(joint::Round {
            signal: r.action.signal, public: event, private: r.reply.environment,
        }),
        Public::Unavailable => None,
    }
}

pub open spec fn packet_row(r: joint::Round<h::Event>) -> Option<Observation> {
    Some(joint::Round { signal: r.signal, public: raw::event(r.public), private: r.private })
}

pub open spec fn external_history(history: History) -> Seq<Option<Observation>> {
    history.map(|_, row| external_row(row))
}

pub open spec fn packet_history(history: h::Full) -> Seq<Option<Observation>> {
    history.map(|_, row| packet_row(row))
}

pub open spec fn guide<D: Hash, P: Primitives, B, C, G>(cs: Seq<m::Channel>,
    p: ordinary::Setup<P, B, C, G>)
    -> chunks::Guide<Original<B, C, G>, Cursor<B, C, G>, Action, Public, Seq<joint::PrivateReply>>
{
    chunks::Guide {
        cursor: |at| at,
        steps: |at, _, action| follow::<D, _, _, _, _>(cs, p, at, action).steps,
        next: |at, _, action| {
            let cut = follow::<D, _, _, _, _>(cs, p, at, action);
            (cut.cursor, reply(cut.row))
        },
    }
}

// The external schedule must issue the original selected action. Its forwarded
// signal must actually be available to the host at selection. The latter
// is a caller's observation-interface obligation, outside this packet model.
pub open spec fn scheduled<Seed, D: Hash, P: Primitives, B, C, G>(cs: Seq<m::Channel>,
    p: ordinary::Setup<P, B, C, G>, policy: Policy<Seed>, tape: Seed, test: Test<Seed>,
    at: Cursor<B, C, G>, history: History, horizon: nat) -> bool
    decreases horizon,
{
    let action = host::host_action(policy, tape, history);
    if horizon == 0 || action.is_none() {
        &&& at.remaining == 0 || selected(p, at.state.local).is_none()
        &&& test(tape, history) == ordinary::vote(p, at.state.local)
    } else {
        let a = action.unwrap();
        let cut = follow::<D, _, _, _, _>(cs, p, at, a);
        &&& selected(p, at.state.local) == Some(a)
        &&& cut.row.is_some()
        &&& scheduled::<_, D, _, _, _, _>(cs, p, policy, tape, test, cut.cursor,
            history.push(host::Round { action: a, reply: reply(cut.row) }), (horizon - 1) as nat)
    }
}

pub proof fn conforms<Seed, D: Hash, P: Primitives, B, C, G>(cs: Seq<m::Channel>,
    p: ordinary::Setup<P, B, C, G>, policy: Policy<Seed>, tape: Seed, test: Test<Seed>,
    at: Cursor<B, C, G>, history: History, horizon: nat)
    requires scheduled::<_, D, _, _, _, _>(cs, p, policy, tape, test, at, history, horizon),
    ensures chunks::conforms(guide::<D, _, _, _, _>(cs, p), cs,
        ordinary::driver::<D, _, _, _, _>(p), policy, tape, test, at, history, horizon),
    decreases horizon,
{
    if horizon > 0 {
        if let Some(action) = host::host_action(policy, tape, history) {
            reached::<D, _, _, _, _>(cs, p, at, action);
            let cut = follow::<D, _, _, _, _>(cs, p, at, action);
            conforms::<_, D, _, _, _, _>(cs, p, policy, tape, test, cut.cursor,
                history.push(host::Round { action, reply: reply(cut.row) }), (horizon - 1) as nat);
        }
    }
}

pub proof fn transcript<Seed, D: Hash, P: Primitives, B, C, G>(cs: Seq<m::Channel>,
    p: ordinary::Setup<P, B, C, G>, policy: Policy<Seed>, tape: Seed, test: Test<Seed>,
    at: Cursor<B, C, G>, history: History, horizon: nat)
    requires scheduled::<_, D, _, _, _, _>(cs, p, policy, tape, test, at, history, horizon),
        external_history(history) == packet_history(at.state.local.history),
    ensures ({
        let end = det::end(guide::<D, _, _, _, _>(cs, p).next, policy, tape, at, history, horizon);
        external_history(end.1) == packet_history(end.0.state.local.history)
    }),
    decreases horizon,
{
    if horizon > 0 {
        if let Some(action) = host::host_action(policy, tape, history) {
            let cut = follow::<D, _, _, _, _>(cs, p, at, action);
            reached::<D, _, _, _, _>(cs, p, at, action);
            let row = cut.row.unwrap();
            let logged = host::Round { action, reply: reply(cut.row) };
            let raw_before = at.state.local.history;
            let raw_after = cut.cursor.state.local.history;
            let after = history.push(logged);
            preserve_row(row);
            assert(external_row(logged) == packet_row(row));
            assert(raw_after == raw_before.push(row));
            assert(external_history(after) =~= external_history(history).push(external_row(logged)));
            assert(packet_history(raw_after) =~= packet_history(raw_before).push(packet_row(row)));
            assert(external_history(after) == packet_history(raw_after));
            transcript::<_, D, _, _, _, _>(cs, p, policy, tape, test, cut.cursor,
                after, (horizon - 1) as nat);
        }
    }
}

}
