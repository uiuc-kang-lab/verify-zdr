//! Route the original raw observer's authorized signal through the staged host.
use crate::{causal, envelope as env, joint, machine, ordinary, raw_driver as raw,
    raw_history as h, signal as stage};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub type Prepared = stage::Prepared<joint::Bytes, joint::Bytes>;
pub type Cuts = stage::Cuts<h::Choice, joint::Bytes, raw::Visible, Seq<joint::PrivateReply>>;
pub type Turns = stage::History<h::Choice, joint::Bytes, raw::Visible, Seq<joint::PrivateReply>>;
pub type Prior = stage::Prior<h::Choice, joint::Bytes, raw::Visible>;

// Commands already sent by the host are carried by the generic stage. The
// original raw observer uses only its original signal/observation pairs.
pub open spec fn public_rows(prior: Prior) -> raw::Public {
    prior.map_values(|r: (joint::Bytes, h::Choice, raw::Visible)| (r.0, r.2))
}

pub open spec fn raw_rows(turns: Turns) -> raw::Full {
    turns.map_values(|r: stage::Round<h::Choice, joint::Bytes, raw::Visible, Seq<joint::PrivateReply>>|
        joint::Round { signal: r.signal, public: r.reply.host, private: r.reply.environment })
}

pub open spec fn host(observer: raw::Observer) -> stage::Host<(), h::Choice, joint::Bytes, raw::Visible> {
    |_, prior, signal| Some((observer.host)(public_rows(prior), signal).0)
}

pub open spec fn command(observer: raw::Observer, history: raw::Public, signal: joint::Bytes) -> causal::Action {
    causal::Action { signal, choice: (observer.host)(history, signal).0 }
}

// Only a fresh consultation can issue a signal. A held ordinary choice
// proceeds on its original input without scheduling another signal cut.
pub open spec fn prepare<P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    s: ordinary::State<B, C, G>) -> Option<Prepared>
{
    if s.problem.is_some() || s.tape.len() == 0 || s.held.is_some() { None }
    else {
        match (p.observer.env)(raw::full(s.history)).0 {
            Some((input, signal)) => Some(Prepared { input, signal }),
            None => None,
        }
    }
}

pub proof fn held_uses_original_choice<P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    s: ordinary::State<B, C, G>, held: ordinary::Turn)
    requires s.held == Some(held), s.problem.is_none(), s.tape.len() > 0, ordinary::coherent(p, s),
    ensures prepare(p, s).is_none(),
        ordinary::choice(p, s) == Some((held.input, held.signal, h::Choice::Original(held.act))),
        command(p.observer, raw::public(joint::host_history(s.history)), held.signal).choice
            == h::Choice::Original(held.act),
{
    causal::selected_host(p, s, causal::Action { signal: held.signal, choice: h::Choice::Original(held.act) });
}

proof fn same_public(original: h::Full, turns: Turns)
    requires raw_rows(turns) == raw::full(original),
    ensures public_rows(stage::prior(turns)) == raw::public(joint::host_history(original)),
{
    let left = public_rows(stage::prior(turns));
    let right = raw::public(joint::host_history(original));
    assert(raw_rows(turns).len() == turns.len());
    assert(raw::full(original).len() == original.len());
    assert(turns.len() == original.len());
    assert(left =~= right) by {
        assert(left.len() == turns.len());
        assert(right.len() == original.len());
        assert forall|i: int| 0 <= i < left.len() implies left[i] == right[i] by {
            let r = turns[i];
            let o = original[i];
            assert(stage::prior(turns)[i] == (r.signal, r.command, r.reply.host));
            assert(joint::host_history(original)[i] == (o.signal, o.public));
            assert(raw_rows(turns)[i] == raw::full(original)[i]);
            assert(raw_rows(turns)[i] == (joint::Round { signal: r.signal, public: r.reply.host,
                private: r.reply.environment }));
            assert(raw::full(original)[i] == (joint::Round { signal: o.signal, public: raw::event(o.public),
                private: o.private }));
        }
    }
}

proof fn append_projection(older: Turns, raw_before: h::Full,
    next: stage::Round<h::Choice, joint::Bytes, raw::Visible, Seq<joint::PrivateReply>>,
    row: joint::Round<h::Event>)
    requires raw_rows(older) == raw::full(raw_before), next.signal == row.signal,
        next.reply.host == raw::event(row.public), next.reply.environment == row.private,
    ensures raw_rows(older.push(next)) == raw::full(raw_before.push(row)),
{
    assert(raw_rows(older).len() == older.len());
    assert(raw::full(raw_before).len() == raw_before.len());
    assert(older.len() == raw_before.len());
    let after = older.push(next);
    let raw_after = raw_before.push(row);
    let projected = raw_rows(after);
    let actual = raw::full(raw_after);
    assert(projected.len() == after.len());
    assert(actual.len() == raw_after.len());
    assert(after.len() == older.len() + 1 && raw_after.len() == raw_before.len() + 1);
    assert(projected =~= actual) by {
        assert forall|i: int| 0 <= i < projected.len() implies projected[i] == actual[i] by {
            let a = after[i];
            let b = raw_after[i];
            assert(projected[i] == (joint::Round { signal: a.signal, public: a.reply.host,
                private: a.reply.environment }));
            assert(actual[i] == (joint::Round { signal: b.signal, public: raw::event(b.public),
                private: b.private }));
            if i < older.len() {
                assert(after[i] == older[i] && raw_after[i] == raw_before[i]);
                assert(raw_rows(older)[i] == raw::full(raw_before)[i]);
                assert(projected[i] == raw_rows(older)[i]);
                assert(actual[i] == raw::full(raw_before)[i]);
            } else {
                assert(after[i] == next && raw_after[i] == row);
            }
        }
    }
}

pub proof fn signal_before_original_choice<P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>,
    s: ordinary::State<B, C, G>, prefix: Cuts, prepared: Prepared)
    requires stage::shaped(prefix), raw_rows(stage::returned(prefix)) == raw::full(s.history),
        prepare(p, s) == Some(prepared),
    ensures ({
        let old = raw::public(joint::host_history(s.history));
        let a = command(p.observer, old, prepared.signal);
        let e = (p.observer.env)(raw::full(s.history));
        let h = (p.observer.host)(old, prepared.signal);
        let notified = prefix.push(stage::signal_row::<h::Choice, joint::Bytes,
            raw::Visible, Seq<joint::PrivateReply>>(prepared.signal));
        &&& env::host_action(stage::policy(host(p.observer)), (), notified) == Some(stage::Action::Command(a.choice))
        &&& stage::returned(notified) == stage::returned(prefix)
        &&& ordinary::choice(p, s) == Some((prepared.input, prepared.signal, a.choice))
        &&& h::turn(raw::lift(p.observer), s.history) ==
            (Some((prepared.input, prepared.signal, a.choice)), e.1 + h.1)
    }),
{
    same_public(s.history, stage::returned(prefix));
    stage::choose_after_signal(host(p.observer), (), prefix, prepared);
}

pub proof fn no_original_choice_on_environment_stop<P: Primitives, B, C, G>(
    p: ordinary::Setup<P, B, C, G>, s: ordinary::State<B, C, G>, prefix: Cuts)
    requires s.held.is_none(), prepare(p, s).is_none(),
    ensures ordinary::choice(p, s).is_none(),
        env::host_action(stage::policy(host(p.observer)), (), prefix.push(stage::end_row())) == None,
        stage::returned(prefix.push(stage::end_row())) == stage::returned(prefix),
{
    stage::environment_ends(host(p.observer), (), prefix);
}

pub proof fn stage_original_return<D: Hash, P: Primitives, B, C, G>(cs: Seq<machine::Channel>,
    p: ordinary::Setup<P, B, C, G>, at: causal::Cursor<B, C, G>, prefix: Cuts, prepared: Prepared)
    requires stage::shaped(prefix), raw_rows(stage::returned(prefix)) == raw::full(at.state.local.history),
        prepare(p, at.state.local) == Some(prepared),
        causal::follow::<D, _, _, _, _>(cs, p, at,
            command(p.observer, raw::public(joint::host_history(at.state.local.history)), prepared.signal)).row.is_some(),
    ensures ({
        let a = command(p.observer, raw::public(joint::host_history(at.state.local.history)), prepared.signal);
        let reached = causal::follow::<D, _, _, _, _>(cs, p, at, a);
        let reply = reached.row.unwrap();
        let first = prefix.push(stage::signal_row(prepared.signal));
        let after = first.push(stage::command_row(a.choice, env::Reply {
            host: raw::event(reply.public), environment: reply.private }));
        &&& causal::selected(p, at.state.local) == Some(a)
        &&& env::host_action(stage::policy(host(p.observer)), (), first) == Some(stage::Action::Command(a.choice))
        &&& raw_rows(stage::returned(after)) == raw::full(reached.cursor.state.local.history)
        &&& reached.steps + reached.cursor.remaining == at.remaining
    }),
{
    let initial = at.state.local.history;
    let a = command(p.observer, raw::public(joint::host_history(initial)), prepared.signal);
    signal_before_original_choice(p, at.state.local, prefix, prepared);
    let reached = causal::follow::<D, _, _, _, _>(cs, p, at, a);
    causal::reached::<D, _, _, _, _>(cs, p, at, a);
    let reply = reached.row.unwrap();
    let out = env::Reply { host: raw::event(reply.public), environment: reply.private };
    stage::exact_return(prefix, prepared.signal, a.choice, out);
    append_projection(stage::returned(prefix), initial,
        stage::Round { signal: prepared.signal, command: a.choice, reply: out }, reply);
}

}
