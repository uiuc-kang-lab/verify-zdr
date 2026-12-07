//! Split the original packet run at certified external action boundaries.
use crate::{deterministic as det, envelope as host, machine as m};
use vstd::prelude::*;

verus! {

pub struct Cursor<S> {
    pub state: m::State<S>,
    pub remaining: nat,
}

pub open spec fn advance<S>(channels: Seq<m::Channel>, driver: m::Driver<S>, at: Cursor<S>, steps: nat)
    -> Cursor<S>
    decreases steps,
{
    if steps == 0 || at.remaining == 0 {
        at
    } else {
        match (driver.choose)(at.state.local) {
            None => at,
            Some(cmd) => advance(channels, driver, Cursor {
                state: m::step(channels, driver, at.state, cmd),
                remaining: (at.remaining - 1) as nat,
            }, (steps - 1) as nat),
        }
    }
}

pub proof fn split<S>(channels: Seq<m::Channel>, driver: m::Driver<S>, at: Cursor<S>, steps: nat)
    ensures ({
        let after = advance(channels, driver, at, steps);
        m::run(channels, driver, at.state, at.remaining) ==
            m::run(channels, driver, after.state, after.remaining)
    }),
    decreases steps,
{
    if steps > 0 && at.remaining > 0 {
        if let Some(cmd) = (driver.choose)(at.state.local) {
            let next = Cursor {
                state: m::step(channels, driver, at.state, cmd),
                remaining: (at.remaining - 1) as nat,
            };
            split(channels, driver, next, (steps - 1) as nat);
        }
    }
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Guide<S, M, A, H, E> {
    pub cursor: spec_fn(M) -> Cursor<S>,
    pub steps: spec_fn(M, host::History<A, H, E>, A) -> nat,
    pub next: det::Next<M, A, H, E>,
}

pub open spec fn conforms<S, M, C, A, H, E>(
    guide: Guide<S, M, A, H, E>, channels: Seq<m::Channel>, driver: m::Driver<S>,
    policy: host::Policy<C, A, H>, tape: C, test: host::Test<C, A, H, E>,
    state: M, history: host::History<A, H, E>, depth: nat,
) -> bool
    decreases depth,
{
    let at = (guide.cursor)(state);
    let action = host::host_action(policy, tape, history);
    if depth == 0 || action.is_none() {
        &&& at.remaining == 0 || (driver.choose)(at.state.local).is_none()
        &&& test(tape, history) == (driver.vote)(at.state.local)
    } else {
        let a = action.unwrap();
        let k = (guide.steps)(state, history, a);
        let row = (guide.next)(state, history, a);
        let next = (guide.cursor)(row.0);
        &&& (driver.choose)(at.state.local).is_some()
        &&& 0 < k <= at.remaining
        &&& next == advance(channels, driver, at, k)
        &&& next.remaining < at.remaining
        &&& conforms(guide, channels, driver, policy, tape, test, row.0,
            history.push(host::Round { action: a, reply: row.1 }), (depth - 1) as nat)
    }
}

pub proof fn vote<S, M, C, A, H, E>(guide: Guide<S, M, A, H, E>,
    channels: Seq<m::Channel>, driver: m::Driver<S>,
    policy: host::Policy<C, A, H>, tape: C, test: host::Test<C, A, H, E>,
    state: M, history: host::History<A, H, E>, depth: nat)
    requires conforms(guide, channels, driver, policy, tape, test, state, history, depth),
    ensures ({
        let at = (guide.cursor)(state);
        det::vote(guide.next, policy, tape, test, state, history, depth)
            == (driver.vote)(m::run(channels, driver, at.state, at.remaining))
    }),
    decreases depth,
{
    if depth > 0 {
        if let Some(a) = host::host_action(policy, tape, history) {
            let row = (guide.next)(state, history, a);
            split(channels, driver, (guide.cursor)(state), (guide.steps)(state, history, a));
            vote(guide, channels, driver, policy, tape, test, row.0,
                history.push(host::Round { action: a, reply: row.1 }), (depth - 1) as nat);
        }
    }
}

}
