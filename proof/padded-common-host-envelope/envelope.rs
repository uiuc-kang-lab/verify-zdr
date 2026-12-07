//! A paired system certificate independent of the adaptive host policy.
use crate::{adaptive_law as law, horizon, tape_law};
use vstd::prelude::*;

verus! {

// Pending operations, timing samples and short reads can all be real
// observations. A private delivery goes in the environment column. A signal
// the environment actually forwarded is part of the host column.
pub struct Reply<Host, Environment> {
    pub host: Host,
    pub environment: Environment,
}

pub struct Round<A, Host, Environment> {
    pub action: A,
    pub reply: Reply<Host, Environment>,
}

pub type History<A, H, E> = Seq<Round<A, H, E>>;
pub type HostView<A, H> = Seq<(A, H)>;
pub type Policy<C, A, H> = spec_fn(C, HostView<A, H>) -> Option<A>;
pub type Test<C, A, H, E> = spec_fn(C, History<A, H, E>) -> bool;
pub type Row<S, H, E> = (S, Reply<H, E>);
pub type Pair<L, R, H, E> = (Row<L, H, E>, Row<R, H, E>);

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct System<L, R, A, H, E> {
    pub left: spec_fn(L, History<A, H, E>, A) -> Seq<Row<L, H, E>>,
    pub right: spec_fn(R, History<A, H, E>, A) -> Seq<Row<R, H, E>>,
    pub pair: spec_fn(L, R, History<A, H, E>, A) -> Seq<Pair<L, R, H, E>>,
    pub support: spec_fn(L, R, History<A, H, E>) -> bool,
    pub allowed: spec_fn(HostView<A, H>, A) -> bool,
}

pub open spec fn host_view<A, H, E>(history: History<A, H, E>) -> HostView<A, H> {
    history.map(|_, row: Round<A, H, E>| (row.action, row.reply.host))
}

pub open spec fn host_action<C, A, H, E>(policy: Policy<C, A, H>, tape: C,
    history: History<A, H, E>) -> Option<A> {
    policy(tape, host_view(history))
}

pub open spec fn lawful<C, A, H>(policy: Policy<C, A, H>, tape: C,
    allowed: spec_fn(HostView<A, H>, A) -> bool) -> bool {
    forall|history: HostView<A, H>| #[trigger] policy(tape, history) matches Some(action)
        ==> allowed(history, action)
}

pub proof fn same_choice<C, A, H, E>(policy: Policy<C, A, H>, tape: C,
    left: History<A, H, E>, right: History<A, H, E>)
    requires host_view(left) == host_view(right),
    ensures host_action(policy, tape, left) == host_action(policy, tape, right),
{}

pub open spec fn ticket<S, A, H, E>(action: A, row: Row<S, H, E>)
    -> law::Ticket<S, Round<A, H, E>> {
    (row.0, Some(Round { action, reply: row.1 }))
}

pub open spec fn paired<L, R, A, H, E>(action: A, row: Pair<L, R, H, E>)
    -> law::Pair<L, R, Round<A, H, E>> {
    (ticket(action, row.0), ticket(action, row.1))
}

pub open spec fn stop<C, A, H, E>(policy: Policy<C, A, H>, tape: C)
    -> law::Test<Round<A, H, E>> {
    |h: History<A, H, E>| host_action(policy, tape, h).is_none()
}

pub open spec fn tickets<S, A, H, E>(table: Seq<Row<S, H, E>>, action: A)
    -> Seq<law::Ticket<S, Round<A, H, E>>> {
    table.map(|_, row| ticket(action, row))
}

pub open spec fn pairs<L, R, A, H, E>(table: Seq<Pair<L, R, H, E>>, action: A)
    -> Seq<law::Pair<L, R, Round<A, H, E>>> {
    table.map(|_, row| paired(action, row))
}

pub open spec fn world<S, C, A, H, E>(
    table: spec_fn(S, History<A, H, E>, A) -> Seq<Row<S, H, E>>,
    policy: Policy<C, A, H>, tape: C,
) -> law::Tickets<S, Round<A, H, E>> {
    |state, h| {
        // A stopped run never consults its table.
        let a = host_action(policy, tape, h).unwrap_or(arbitrary::<A>());
        tickets(table(state, h, a), a)
    }
}

pub open spec fn joint<L, R, C, A, H, E>(system: System<L, R, A, H, E>,
    policy: Policy<C, A, H>, tape: C) -> law::Pairs<L, R, Round<A, H, E>> {
    |x, y, h| {
        let a = host_action(policy, tape, h).unwrap_or(arbitrary::<A>());
        pairs((system.pair)(x, y, h, a), a)
    }
}

pub open spec fn kept<L, R, A, H, E>(rows: Seq<Pair<L, R, H, E>>, action: A) -> nat {
    horizon::overlaps(pairs(rows, action))
}

pub open spec fn columns_at<L, R, A, H, E>(system: System<L, R, A, H, E>, x: L, y: R,
    h: History<A, H, E>, a: A, n: nat) -> bool {
    law::columns(tickets((system.left)(x, h, a), a), tickets((system.right)(y, h, a), a),
        pairs((system.pair)(x, y, h, a), a), n)
}

pub open spec fn normalized<L, R, A, H, E>(system: System<L, R, A, H, E>, n: nat) -> bool {
    forall|x: L, y: R, h: History<A, H, E>, a: A|
        #[trigger] columns_at(system, x, y, h, a, n)
}

pub open spec fn envelope<L, R, A, H, E>(system: System<L, R, A, H, E>, n: nat,
    keep: spec_fn(nat) -> nat, end: nat) -> bool {
    &&& forall|k: nat| 0 < k <= end ==> #[trigger] keep(k) <= n
    &&& forall|x: L, y: R, h: History<A, H, E>, a: A|
        h.len() < end && (system.support)(x, y, h) && (system.allowed)(host_view(h), a)
            ==> #[trigger] kept((system.pair)(x, y, h, a), a) >= keep((end - h.len()) as nat)
    &&& forall|x: L, y: R, h: History<A, H, E>, a: A, i: int|
        0 <= i < (system.pair)(x, y, h, a).len() && (system.support)(x, y, h)
            && (system.allowed)(host_view(h), a) ==> ({
            let row = #[trigger] (system.pair)(x, y, h, a)[i];
            row.0.1 == row.1.1 ==> (system.support)(row.0.0, row.1.0,
                h.push(Round { action: a, reply: row.0.1 }))
        })
}

proof fn reachable_covers<L, R, C, A, H, E>(system: System<L, R, A, H, E>,
    policy: Policy<C, A, H>, tape: C, x: L, y: R, h: History<A, H, E>,
    n: nat, keep: spec_fn(nat) -> nat, depth: nat, end: nat)
    requires normalized(system, n), envelope(system, n, keep, end), h.len() + depth == end,
        lawful(policy, tape, system.allowed), (system.support)(x, y, h),
    ensures horizon::covers(joint(system, policy, tape), x, y, h,
        stop(policy, tape), n, keep, depth),
    decreases depth,
{
    if depth > 0 && host_action(policy, tape, h).is_some() {
        let a = host_action(policy, tape, h).unwrap();
        let rows = (system.pair)(x, y, h, a);
        let p = joint(system, policy, tape);
        let next = (depth - 1) as nat;
        assert((system.allowed)(host_view(h), a));
        assert(columns_at(system, x, y, h, a, n));
        assert(law::columns(world(system.left, policy, tape)(x, h),
            world(system.right, policy, tape)(y, h), p(x, y, h), n));
        assert(kept(rows, a) >= keep(depth));
        assert forall|i: int| 0 <= i < p(x, y, h).len() && horizon::agrees(#[trigger] p(x, y, h)[i])
            implies horizon::covers(p, p(x, y, h)[i].0.0, p(x, y, h)[i].1.0,
                h.push(p(x, y, h)[i].0.1.unwrap()), stop(policy, tape), n, keep, next) by {
            let q = rows[i];
            assert(p(x, y, h)[i] == paired(a, q));
            assert(q.0.1 == q.1.1);
            let updated = h.push(Round { action: a, reply: q.0.1 });
            assert((system.support)(q.0.0, q.1.0, updated));
            reachable_covers(system, policy, tape, q.0.0, q.1.0, updated, n, keep, next, end);
        }
    }
}

pub open spec fn votes<S, C, A, H, E>(
    table: spec_fn(S, History<A, H, E>, A) -> Seq<Row<S, H, E>>,
    policy: Policy<C, A, H>, tape: C, test: Test<C, A, H, E>, state: S,
    history: History<A, H, E>, n: nat, depth: nat,
) -> nat {
    tape_law::tally(n, depth, |words| tape_law::run(world(table, policy, tape), state, history,
        stop(policy, tape), |h| test(tape, h), |_, _| false, words))
}

pub open spec fn loss<L, R, C, A, H, E>(system: System<L, R, A, H, E>,
    policy: Policy<C, A, H>, tape: C, x: L, y: R,
    h: History<A, H, E>, n: nat, depth: nat) -> nat {
    law::charge(joint(system, policy, tape), x, y, stop(policy, tape), h, n, depth)
}

// The conditional certificate contains neither the strategy nor its tape.
// Each vote count runs its own system conditional laws with its own words.
pub proof fn all_policies<L, R, C, A, H, E>(system: System<L, R, A, H, E>,
    policy: Policy<C, A, H>, tape: C, test: Test<C, A, H, E>,
    x: L, y: R, h: History<A, H, E>, n: nat, keep: spec_fn(nat) -> nat, depth: nat)
    requires n > 0, normalized(system, n), envelope(system, n, keep, h.len() + depth),
        lawful(policy, tape, system.allowed), (system.support)(x, y, h),
    ensures ({
        let a = votes(system.left, policy, tape, test, x, h, n, depth);
        let b = votes(system.right, policy, tape, test, y, h, n, depth);
        let charged = loss(system, policy, tape, x, y, h, n, depth);
        &&& a <= b + charged && b <= a + charged
        &&& charged + horizon::product(keep, depth) <= law::volume(n, depth)
    }),
{
    let left = world(system.left, policy, tape);
    let right = world(system.right, policy, tape);
    let p = joint(system, policy, tape);
    let done = stop(policy, tape);
    let f = |history: History<A, H, E>| test(tape, history);
    assert forall|u: L, v: R, history: History<A, H, E>|
        #[trigger] law::columns(left(u, history), right(v, history), p(u, v, history), n) by {
        let a = host_action(policy, tape, history).unwrap_or(arbitrary::<A>());
        assert(columns_at(system, u, v, history, a, n));
    }
    assert forall|s: L, t: History<A, H, E>| #[trigger] left(s, t).len() == n by {
        assert(law::columns(left(s, t), right(y, t), p(s, y, t), n));
    }
    assert forall|s: R, t: History<A, H, E>| #[trigger] right(s, t).len() == n by {
        assert(law::columns(left(x, t), right(s, t), p(x, s, t), n));
    }
    tape_law::independent(left, x, h, done, f, |_, _| false, n, depth);
    tape_law::independent(right, y, h, done, f, |_, _| false, n, depth);
    law::stopped(left, right, p, x, y, done, f, |_, _| false, |_, _| false, h, n, depth);
    reachable_covers(system, policy, tape, x, y, h, n, keep, depth, h.len() + depth);
    horizon::bounded(p, x, y, h, done, n, keep, depth);
}

pub proof fn stop_is_absorbing<S, C, A, H, E>(
    table: spec_fn(S, History<A, H, E>, A) -> Seq<Row<S, H, E>>,
    policy: Policy<C, A, H>, tape: C, test: Test<C, A, H, E>,
    state: S, h: History<A, H, E>, n: nat, depth: nat,
)
    requires host_action(policy, tape, h).is_none(),
    ensures votes(table, policy, tape, test, state, h, n, depth)
        == if test(tape, h) { law::volume(n, depth) } else { 0nat },
{
    let f = |words: tape_law::Tape| tape_law::run(world(table, policy, tape), state, h,
        stop(policy, tape), |h| test(tape, h), |_, _| false, words);
    assert(f =~= (|_: tape_law::Tape| test(tape, h)));
    tape_law::constant(n, depth, test(tape, h));
}

pub struct Setup<L, R, C> {
    pub left: L,
    pub right: R,
    pub tape: C,
    pub weight: nat,
}

pub open spec fn weighted<T>(rows: Seq<T>, weight: spec_fn(T) -> nat,
    count: spec_fn(T) -> nat) -> nat {
    law::sum(rows, |row| weight(row) * count(row))
}

proof fn aggregate<T>(rows: Seq<T>, weight: spec_fn(T) -> nat,
    a: spec_fn(T) -> nat, b: spec_fn(T) -> nat, slack: nat)
    requires forall|row: T| rows.contains(row)
        ==> #[trigger] weight(row) * a(row) <= weight(row) * b(row) + weight(row) * slack,
    ensures weighted(rows, weight, a) <= weighted(rows, weight, b) + law::sum(rows, weight) * slack,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        let row = rows.last();
        assert forall|x: T| prefix.contains(x) implies
            #[trigger] weight(x) * a(x) <= weight(x) * b(x) + weight(x) * slack by {
            let i = choose|i: int| 0 <= i < prefix.len() && prefix[i] == x;
            assert(rows[i] == x);
        }
        aggregate(prefix, weight, a, b, slack);
        assert(rows[rows.len() - 1] == row);
        assert(rows.contains(row));
        let w = weight(row);
        let m = law::sum(prefix, weight);
        assert((m + w) * slack == m * slack + w * slack) by(nonlinear_arith);
    }
}

// Average over a common weighted population of setups and host tapes.
// No probability assignment to the selected host actions is needed.
pub proof fn shared_tapes<L, R, C, A, H, E>(system: System<L, R, A, H, E>,
    policy: Policy<C, A, H>, test: Test<C, A, H, E>, rows: Seq<Setup<L, R, C>>,
    h: History<A, H, E>, n: nat, keep: spec_fn(nat) -> nat, depth: nat)
    requires n > 0, normalized(system, n), envelope(system, n, keep, h.len() + depth),
        forall|row: Setup<L, R, C>| rows.contains(row) && row.weight > 0
            ==> lawful(policy, row.tape, system.allowed) && (system.support)(row.left, row.right, h),
    ensures ({
        let weight = |row: Setup<L, R, C>| row.weight;
        let a = weighted(rows, weight, |row: Setup<L, R, C>|
            votes(system.left, policy, row.tape, test, row.left, h, n, depth));
        let b = weighted(rows, weight, |row: Setup<L, R, C>|
            votes(system.right, policy, row.tape, test, row.right, h, n, depth));
        let mass = law::sum(rows, weight);
        let kept = horizon::product(keep, depth);
        let total = law::volume(n, depth);
        &&& a + mass * kept <= b + mass * total
        &&& b + mass * kept <= a + mass * total
    }),
{
    let weight = |row: Setup<L, R, C>| row.weight;
    let a = |row: Setup<L, R, C>| votes(system.left, policy, row.tape, test, row.left, h, n, depth);
    let b = |row: Setup<L, R, C>| votes(system.right, policy, row.tape, test, row.right, h, n, depth);
    let retained = horizon::product(keep, depth);
    let total = law::volume(n, depth);
    let slack = (total - retained) as nat;
    assert forall|row: Setup<L, R, C>| rows.contains(row) implies
        #[trigger] weight(row) * a(row) <= weight(row) * b(row) + weight(row) * slack
        && #[trigger] weight(row) * b(row) <= weight(row) * a(row) + weight(row) * slack by {
        let w = weight(row);
        let l = a(row);
        let r = b(row);
        if w > 0 {
            all_policies(system, policy, row.tape, test, row.left, row.right, h, n, keep, depth);
            assert(w * l <= w * r + w * slack && w * r <= w * l + w * slack)
                by(nonlinear_arith) requires l <= r + slack, r <= l + slack, w >= 0;
        } else {
            assert(w * l == 0 && w * r == 0 && w * slack == 0)
                by(nonlinear_arith) requires w == 0;
        }
    }
    aggregate(rows, weight, a, b, slack);
    aggregate(rows, weight, b, a, slack);
    let m = law::sum(rows, weight);
    let p = joint(system, policy, arbitrary::<C>());
    horizon::bounded(p, arbitrary::<L>(), arbitrary::<R>(), h,
        |_: History<A, H, E>| true, n, keep, depth);
    assert(m * slack + m * retained == m * total) by(nonlinear_arith)
        requires slack + retained == total;
}

pub enum Probe { Pending, Byte(u8), Absent }

pub proof fn pending_is_a_reached_observation()
    ensures ({
        let wait = Reply { host: Probe::Pending, environment: () };
        let byte = Reply { host: Probe::Byte(0), environment: () };
        let absent = Reply { host: Probe::Absent, environment: () };
        let first = |(): (), view: HostView<bool, Probe>| {
            if view.len() == 0 || view.last().1 is Byte { Some(true) } else { None }
        };
        &&& horizon::agrees(paired(false, (((), wait), ((), wait))))
        &&& !horizon::agrees(paired(false, (((), wait), ((), byte))))
        &&& !horizon::agrees(paired(false, (((), wait), ((), absent))))
        &&& host_action(first, (), seq![Round { action: false, reply: wait }]).is_none()
        &&& host_action(first, (), seq![Round { action: false, reply: byte }]) == Some(true)
    }),
{}

}
