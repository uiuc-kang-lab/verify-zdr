//! Expose the actual environment signal before the host chooses a command.
use crate::envelope as env;
use vstd::prelude::*;

verus! {

pub struct Prepared<I, G> {
    pub input: I,
    pub signal: G,
}

pub enum Action<A> {
    Signal,
    Command(A),
}

pub enum Public<G, H> {
    Signal(G),
    Reply(H),
    End,
}

pub type Cut<A, G, H, E> = env::Round<Action<A>, Public<G, H>, Option<E>>;
pub type Cuts<A, G, H, E> = Seq<Cut<A, G, H, E>>;
pub type View<A, G, H> = env::HostView<Action<A>, Public<G, H>>;

pub struct Round<A, G, H, E> {
    pub signal: G,
    pub command: A,
    pub reply: env::Reply<H, E>,
}

pub type History<A, G, H, E> = Seq<Round<A, G, H, E>>;
pub type Prior<A, G, H> = Seq<(G, A, H)>;
pub type Host<C, A, G, H> = spec_fn(C, Prior<A, G, H>, G) -> Option<A>;

pub open spec fn prior<A, G, H, E>(h: History<A, G, H, E>) -> Prior<A, G, H> {
    h.map_values(|r: Round<A, G, H, E>| (r.signal, r.command, r.reply.host))
}

pub open spec fn signal_row<A, G, H, E>(signal: G) -> Cut<A, G, H, E> {
    env::Round { action: Action::Signal,
        reply: env::Reply { host: Public::Signal(signal), environment: None } }
}

pub open spec fn command_row<A, G, H, E>(command: A, reply: env::Reply<H, E>) -> Cut<A, G, H, E> {
    env::Round { action: Action::Command(command),
        reply: env::Reply { host: Public::Reply(reply.host), environment: Some(reply.environment) } }
}

pub open spec fn end_row<A, G, H, E>() -> Cut<A, G, H, E> {
    env::Round { action: Action::Signal,
        reply: env::Reply { host: Public::End, environment: None } }
}

pub open spec fn pending<A, G, H>(view: View<A, G, H>) -> Option<G> {
    if view.len() == 0 { None }
    else {
        match view.last() {
            (Action::Signal, Public::Signal(g)) => Some(g),
            _ => None,
        }
    }
}

pub open spec fn completed<A, G, H>(view: View<A, G, H>) -> Prior<A, G, H>
    decreases view.len(),
{
    if view.len() == 0 { seq![] }
    else {
        let older = view.drop_last();
        let summary = completed(older);
        match (pending(older), view.last()) {
            (Some(signal), (Action::Command(command), Public::Reply(reply))) =>
                summary.push((signal, command, reply)),
            _ => summary,
        }
    }
}

pub open spec fn policy<C, A, G, H>(host: Host<C, A, G, H>) -> env::Policy<C, Action<A>, Public<G, H>> {
    |tape, view: View<A, G, H>| {
        if view.len() > 0 && view.last() == (Action::Signal, Public::End) { None }
        else {
            match pending(view) {
                Some(signal) => match host(tape, completed(view), signal) {
                    Some(a) => Some(Action::Command(a)),
                    None => None,
                },
                None => Some(Action::Signal),
            }
        }
    }
}

pub open spec fn returned<A, G, H, E>(h: Cuts<A, G, H, E>) -> History<A, G, H, E>
    decreases h.len(),
{
    if h.len() == 0 { seq![] }
    else {
        let older = h.drop_last();
        let summary = returned(older);
        let r = h.last();
        match (pending(env::host_view(older)), r.action, r.reply.host, r.reply.environment) {
            (Some(signal), Action::Command(command), Public::Reply(host), Some(environment)) =>
                summary.push(Round { signal, command, reply: env::Reply { host, environment } }),
            _ => summary,
        }
    }
}

proof fn view_append<A, G, H, E>(h: Cuts<A, G, H, E>, r: Cut<A, G, H, E>)
    ensures env::host_view(h.push(r)) == env::host_view(h).push((r.action, r.reply.host)),
{
    assert(env::host_view(h.push(r)) =~= env::host_view(h).push((r.action, r.reply.host)));
}

pub open spec fn shaped<A, G, H, E>(h: Cuts<A, G, H, E>) -> bool {
    forall|i: int| 0 <= i < h.len() && (#[trigger] h[i]).reply.host is Reply
        ==> h[i].reply.environment.is_some()
}

pub proof fn prefix<A, G, H, E>(h: Cuts<A, G, H, E>)
    requires shaped(h),
    ensures prior(returned(h)) == completed(env::host_view(h)),
    decreases h.len(),
{
    if h.len() > 0 {
        let older = h.drop_last();
        let r = h.last();
        assert(shaped(older)) by {
            assert forall|i: int| 0 <= i < older.len() && (#[trigger] older[i]).reply.host is Reply
                implies older[i].reply.environment.is_some() by { assert(older[i] == h[i]); }
        }
        prefix(older);
        assert(h =~= older.push(r));
        view_append(older, r);
        let seen = env::host_view(h);
        assert(seen.drop_last() =~= env::host_view(older));
        if let (Some(signal), Action::Command(command), Public::Reply(host), Some(environment)) =
            (pending(env::host_view(older)), r.action, r.reply.host, r.reply.environment)
        {
            let done = returned(older);
            let row = Round { signal, command, reply: env::Reply { host, environment } };
            assert(prior(done.push(row)) =~= prior(done).push((signal, command, host)));
        } else if pending(env::host_view(older)).is_some()
            && r.action is Command && r.reply.host is Reply
        {
            assert(r == h[h.len() - 1]);
            assert(r.reply.environment.is_some());
            assert(false);
        }
    }
}

pub proof fn choose_after_signal<I, C, A, G, H, E>(host: Host<C, A, G, H>, tape: C,
    h: Cuts<A, G, H, E>, prepared: Prepared<I, G>)
    requires shaped(h),
    ensures ({
        let staged = h.push(signal_row::<A, G, H, E>(prepared.signal));
        let original = host(tape, prior(returned(h)), prepared.signal);
        &&& returned(staged) == returned(h)
        &&& env::host_action(policy(host), tape, staged) == (
            match original { Some(a) => Some(Action::Command(a)), None => None })
    }),
{
    prefix(h);
    let row = signal_row::<A, G, H, E>(prepared.signal);
    let staged = h.push(row);
    view_append(h, row);
    assert(staged.drop_last() =~= h);
    let seen = env::host_view(staged);
    assert(seen.drop_last() =~= env::host_view(h));
}

pub proof fn same_before_command<I, C, A, G, H, E>(host: Host<C, A, G, H>, tape: C,
    left: Cuts<A, G, H, E>, right: Cuts<A, G, H, E>, l: Prepared<I, G>, r: Prepared<I, G>)
    requires env::host_view(left) == env::host_view(right), l.signal == r.signal,
    ensures env::host_action(policy(host), tape, left.push(signal_row(l.signal)))
        == env::host_action(policy(host), tape, right.push(signal_row(r.signal))),
{
    view_append(left, signal_row(l.signal));
    view_append(right, signal_row(r.signal));
}

pub proof fn exact_return<A, G, H, E>(h: Cuts<A, G, H, E>, signal: G,
    command: A, reply: env::Reply<H, E>)
    ensures returned(h.push(signal_row(signal)).push(command_row(command, reply)))
        == returned(h).push(Round { signal, command, reply }),
{
    let row = signal_row::<A, G, H, E>(signal);
    let mid = h.push(row);
    let end = mid.push(command_row(command, reply));
    view_append(h, row);
    assert(mid.drop_last() =~= h);
    assert(end.drop_last() =~= mid);
    assert(returned(mid) == returned(h));
    assert(pending(env::host_view(mid)) == Some(signal));
}

pub proof fn environment_ends<C, A, G, H, E>(host: Host<C, A, G, H>, tape: C,
    h: Cuts<A, G, H, E>)
    ensures env::host_action(policy(host), tape, h.push(end_row())) == None,
        returned(h.push(end_row())) == returned(h),
{
    view_append(h, end_row());
    assert(h.push(end_row()).drop_last() =~= h);
}

pub type Prepare<S, I, A, G, H, E, N> =
    spec_fn(S, History<A, G, H, E>, N) -> Option<Prepared<I, G>>;
pub type Execute<S, I, A, G, H, E, M> =
    spec_fn(S, History<A, G, H, E>, Prepared<I, G>, A, M) -> (S, env::Reply<H, E>);

// A tape fixes each environment consultation and its following command. Its
// joint distribution is arbitrary, and a stop leaves the remaining tape unused.
pub open spec fn direct<S, I, C, A, G, H, E, N, M>(
    prepare: Prepare<S, I, A, G, H, E, N>, execute: Execute<S, I, A, G, H, E, M>,
    host: Host<C, A, G, H>, tape: C, state: S, h: History<A, G, H, E>, draws: Seq<(N, M)>)
    -> (S, History<A, G, H, E>)
    decreases draws.len(),
{
    if draws.len() == 0 { (state, h) }
    else {
        match prepare(state, h, draws[0].0) {
            None => (state, h),
            Some(next) => match host(tape, prior(h), next.signal) {
                None => (state, h),
                Some(command) => {
                    let (s, reply) = execute(state, h, next, command, draws[0].1);
                    direct(prepare, execute, host, tape, s,
                        h.push(Round { signal: next.signal, command, reply }), draws.skip(1))
                },
            },
        }
    }
}

pub open spec fn staged<S, I, C, A, G, H, E, N, M>(
    prepare: Prepare<S, I, A, G, H, E, N>, execute: Execute<S, I, A, G, H, E, M>,
    host: Host<C, A, G, H>, tape: C, state: S, h: Cuts<A, G, H, E>, draws: Seq<(N, M)>)
    -> (S, Cuts<A, G, H, E>)
    decreases draws.len(),
{
    if draws.len() == 0 { (state, h) }
    else {
        match prepare(state, returned(h), draws[0].0) {
            None => (state, h.push(end_row())),
            Some(next) => {
                let pending = h.push(signal_row(next.signal));
                match env::host_action(policy(host), tape, pending) {
                    Some(Action::Command(command)) => {
                        let (s, reply) = execute(state, returned(h), next, command, draws[0].1);
                        staged(prepare, execute, host, tape, s,
                            pending.push(command_row(command, reply)), draws.skip(1))
                    },
                    _ => (state, pending),
                }
            },
        }
    }
}

proof fn shaped_append<A, G, H, E>(h: Cuts<A, G, H, E>, r: Cut<A, G, H, E>)
    requires shaped(h), r.reply.host is Reply ==> r.reply.environment.is_some(),
    ensures shaped(h.push(r)),
{
    let next = h.push(r);
    assert forall|i: int| 0 <= i < next.len() && (#[trigger] next[i]).reply.host is Reply
        implies next[i].reply.environment.is_some() by {
        if i < h.len() { assert(next[i] == h[i]); }
        else { assert(next[i] == r); }
    }
}

pub proof fn same_run<S, I, C, A, G, H, E, N, M>(
    prepare: Prepare<S, I, A, G, H, E, N>, execute: Execute<S, I, A, G, H, E, M>,
    host: Host<C, A, G, H>, tape: C, state: S, h: Cuts<A, G, H, E>, draws: Seq<(N, M)>)
    requires shaped(h),
    ensures ({
        let one = direct(prepare, execute, host, tape, state, returned(h), draws);
        let split = staged(prepare, execute, host, tape, state, h, draws);
        &&& one.0 == split.0
        &&& one.1 == returned(split.1)
    }),
    decreases draws.len(),
{
    if draws.len() > 0 {
        match prepare(state, returned(h), draws[0].0) {
            None => { environment_ends(host, tape, h); },
            Some(next) => {
                choose_after_signal(host, tape, h, next);
                if let Some(command) = host(tape, prior(returned(h)), next.signal) {
                    let (s, reply) = execute(state, returned(h), next, command, draws[0].1);
                    let row = signal_row::<A, G, H, E>(next.signal);
                    exact_return(h, next.signal, command, reply);
                    shaped_append(h, row);
                    shaped_append(h.push(row), command_row(command, reply));
                    same_run(prepare, execute, host, tape, s,
                        h.push(row).push(command_row(command, reply)), draws.skip(1));
                }
            },
        }
    }
}

}
