//! The original stopped packet ballot is unchanged by duplicating its model tickets.
use crate::{adaptive_law as law, envelope as host, tape_law as tapes};
use vstd::prelude::*;

verus! {

pub type Table<S, A, H, E> = spec_fn(S, host::History<A, H, E>, A) -> Seq<host::Row<S, H, E>>;
pub type Next<S, A, H, E> = spec_fn(S, host::History<A, H, E>, A) -> host::Row<S, H, E>;

pub open spec fn end<S, C, A, H, E>(next: Next<S, A, H, E>, policy: host::Policy<C, A, H>,
    tape: C, state: S, history: host::History<A, H, E>, depth: nat)
    -> (S, host::History<A, H, E>)
    decreases depth,
{
    if depth == 0 {
        (state, history)
    } else {
        match host::host_action(policy, tape, history) {
            None => (state, history),
            Some(action) => {
                let row = next(state, history, action);
                end(next, policy, tape, row.0,
                    history.push(host::Round { action, reply: row.1 }), (depth - 1) as nat)
            },
        }
    }
}

pub open spec fn vote<S, C, A, H, E>(next: Next<S, A, H, E>, policy: host::Policy<C, A, H>,
    tape: C, test: host::Test<C, A, H, E>, state: S, history: host::History<A, H, E>, depth: nat)
    -> bool {
    test(tape, end(next, policy, tape, state, history, depth).1)
}

// Only the selected action at a reached, live cut needs this equality.
// Both the actual successor and the complete reply must agree.
pub open spec fn agrees<S, C, A, H, E>(table: Table<S, A, H, E>, next: Next<S, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, state: S, history: host::History<A, H, E>,
    width: nat, depth: nat) -> bool
    decreases depth,
{
    depth == 0 || match host::host_action(policy, tape, history) {
        None => true,
        Some(action) => {
            let rows = table(state, history, action);
            let row = next(state, history, action);
            &&& rows.len() == width
            &&& forall|i: int| 0 <= i < rows.len() ==> #[trigger] rows[i] == row
            &&& agrees(table, next, policy, tape, row.0,
                history.push(host::Round { action, reply: row.1 }), width, (depth - 1) as nat)
        },
    }
}

pub open spec fn valid(words: tapes::Tape, width: nat) -> bool {
    forall|i: int| 0 <= i < words.len() ==> #[trigger] words[i] < width
}

proof fn same_sum<X>(rows: Seq<X>, a: spec_fn(X) -> nat, b: spec_fn(X) -> nat)
    requires forall|i: int| 0 <= i < rows.len() ==> #[trigger] a(rows[i]) == b(rows[i]),
    ensures law::sum(rows, a) == law::sum(rows, b),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() implies #[trigger] a(prefix[i]) == b(prefix[i]) by {
            assert(prefix[i] == rows[i]);
        }
        same_sum(prefix, a, b);
        assert(rows.last() == rows[rows.len() - 1]);
    }
}

proof fn tally_extensional(width: nat, depth: nat, a: tapes::Ballot, b: tapes::Ballot)
    requires forall|words: tapes::Tape| words.len() == depth && valid(words, width)
        ==> #[trigger] a(words) == b(words),
    ensures tapes::tally(width, depth, a) == tapes::tally(width, depth, b),
    decreases depth,
{
    if depth == 0 {
        assert(valid(Seq::empty(), width));
    } else {
        let suffix = (depth - 1) as nat;
        let rows = tapes::slots(width);
        let x = tapes::branches(width, suffix, a);
        let y = tapes::branches(width, suffix, b);
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] x(rows[i]) == y(rows[i]) by {
            let first = rows[i];
            let f = |tail: tapes::Tape| a(seq![first] + tail);
            let g = |tail: tapes::Tape| b(seq![first] + tail);
            assert forall|tail: tapes::Tape| tail.len() == suffix && valid(tail, width)
                implies #[trigger] f(tail) == g(tail) by {
                let full = seq![first] + tail;
                assert forall|j: int| 0 <= j < full.len() implies #[trigger] full[j] < width by {
                    if j == 0 {
                        assert(full[j] == first && first == i as nat);
                    } else {
                        assert(full[j] == tail[j - 1]);
                    }
                }
                assert(full.len() == depth);
            }
            tally_extensional(width, suffix, f, g);
        }
        same_sum(rows, x, y);
    }
}

pub proof fn each_tape<S, C, A, H, E>(table: Table<S, A, H, E>, next: Next<S, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, test: host::Test<C, A, H, E>,
    state: S, history: host::History<A, H, E>, width: nat, words: tapes::Tape)
    requires valid(words, width), agrees(table, next, policy, tape, state, history, width, words.len()),
    ensures tapes::run(host::world(table, policy, tape), state, history, host::stop(policy, tape),
        |h| test(tape, h), |_, _| false, words)
        == vote(next, policy, tape, test, state, history, words.len()),
    decreases words.len(),
{
    if words.len() > 0 {
        if let Some(action) = host::host_action(policy, tape, history) {
            let rows = table(state, history, action);
            let row = next(state, history, action);
            assert(rows[words[0] as int] == row);
            assert(host::world(table, policy, tape)(state, history)[words[0] as int] == host::ticket(action, row));
            let suffix = words.skip(1);
            assert forall|i: int| 0 <= i < suffix.len() implies #[trigger] suffix[i] < width by {
                assert(suffix[i] == words[i + 1]);
            }
            each_tape(table, next, policy, tape, test, row.0,
                history.push(host::Round { action, reply: row.1 }), width, suffix);
        }
    }
}

pub proof fn tally<S, C, A, H, E>(table: Table<S, A, H, E>, next: Next<S, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, test: host::Test<C, A, H, E>,
    state: S, history: host::History<A, H, E>, width: nat, depth: nat)
    requires agrees(table, next, policy, tape, state, history, width, depth),
    ensures host::votes(table, policy, tape, test, state, history, width, depth)
        == if vote(next, policy, tape, test, state, history, depth) { law::volume(width, depth) } else { 0nat },
{
    let bit = vote(next, policy, tape, test, state, history, depth);
    let actual = |words: tapes::Tape| tapes::run(host::world(table, policy, tape), state, history,
        host::stop(policy, tape), |h| test(tape, h), |_, _| false, words);
    let constant = |_: tapes::Tape| bit;
    assert forall|words: tapes::Tape| words.len() == depth && valid(words, width)
        implies #[trigger] actual(words) == constant(words) by {
        each_tape(table, next, policy, tape, test, state, history, width, words);
    }
    tally_extensional(width, depth, actual, constant);
    tapes::constant(width, depth, bit);
}

pub open spec fn repeated<S, A, H, E>(next: Next<S, A, H, E>, width: nat) -> Table<S, A, H, E> {
    |s, h, action| Seq::new(width, |_: int| next(s, h, action))
}

pub proof fn repeat_agrees<S, C, A, H, E>(next: Next<S, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, state: S, history: host::History<A, H, E>,
    width: nat, depth: nat)
    ensures agrees(repeated(next, width), next, policy, tape, state, history, width, depth),
    decreases depth,
{
    if depth > 0 {
        if let Some(action) = host::host_action(policy, tape, history) {
            let row = next(state, history, action);
            repeat_agrees(next, policy, tape, row.0,
                history.push(host::Round { action, reply: row.1 }), width, (depth - 1) as nat);
        }
    }
}

pub proof fn repeated_tally<S, C, A, H, E>(next: Next<S, A, H, E>,
    policy: host::Policy<C, A, H>, tape: C, test: host::Test<C, A, H, E>,
    state: S, history: host::History<A, H, E>, width: nat, depth: nat)
    ensures host::votes(repeated(next, width), policy, tape, test, state, history, width, depth)
        == if vote(next, policy, tape, test, state, history, depth) { law::volume(width, depth) } else { 0nat },
{
    repeat_agrees(next, policy, tape, state, history, width, depth);
    tally(repeated(next, width), next, policy, tape, test, state, history, width, depth);
}

pub open spec fn selected_stop() -> host::Policy<(), bool, u8> {
    |_: (), seen: host::HostView<bool, u8>| if seen.len() == 0 { Some(true) } else { None }
}

pub open spec fn observe_stop() -> host::Test<(), bool, u8, bool> {
    |_: (), history: host::History<bool, u8, bool>|
        history.len() == 1 && history[0].action && history[0].reply.host == 7 && history[0].reply.environment
}

pub open spec fn one_step() -> Next<(), bool, u8, bool> {
    |_, _, _| ((), host::Reply { host: 7u8, environment: true })
}

pub open spec fn no_rows_after_stop() -> Table<(), bool, u8, bool> {
    |state, history: host::History<bool, u8, bool>, action| {
        if history.len() == 0 { repeated(one_step(), 4)(state, history, action) } else { Seq::empty() }
    }
}

pub proof fn early_stop_keeps_unused_words()
    ensures host::votes(no_rows_after_stop(), selected_stop(), (), observe_stop(), (),
        Seq::empty(), 4, 3) == 64,
{
    let table = no_rows_after_stop();
    let program = selected_stop();
    let test = observe_stop();
    let next = one_step();
    let prior = Seq::empty();
    let row = next((), prior, true);
    let history = prior.push(host::Round { action: true, reply: row.1 });
    assert(host::host_action(program, (), prior) == Some(true));
    assert(host::host_action(program, (), history).is_none());
    assert(agrees(table, next, program, (), row.0, history, 4, 2));
    assert(agrees(table, next, program, (), (), prior, 4, 3));
    reveal_with_fuel(end, 3);
    assert(end(next, program, (), row.0, history, 2) == (row.0, history));
    assert(end(next, program, (), (), prior, 3) == (row.0, history));
    assert(vote(next, program, (), test, (), prior, 3));
    assert(law::volume(4, 3) == 64) by(compute);
    tally(table, next, program, (), test, (), prior, 4, 3);
}

}
