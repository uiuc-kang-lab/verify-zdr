//! Build complete transition couplings from indexed routine and exceptional rows.
use crate::{adaptive_law as law, envelope as env, supported};
use vstd::prelude::*;
use vstd::seq_lib::{to_multiset_build, to_multiset_contains, to_multiset_len, to_multiset_remove};

verus! {

pub struct Link<W> {
    pub left: int,
    pub right: int,
    pub transport: W,
}

pub struct Plan<W> {
    pub routine: Seq<Link<W>>,
    pub exceptional: Seq<(int, int)>,
}

pub open spec fn indices<W>(plan: Plan<W>) -> Seq<(int, int)> {
    plan.routine.map_values(|row: Link<W>| (row.left, row.right)) + plan.exceptional
}

pub open spec fn identity(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| i)
}

pub open spec fn permutation(positions: Seq<int>, n: nat) -> bool {
    positions.to_multiset() == identity(n).to_multiset()
}

pub open spec fn valid<W>(plan: Plan<W>, n: nat) -> bool {
    &&& permutation(indices(plan).map_values(|r: (int, int)| r.0), n)
    &&& permutation(indices(plan).map_values(|r: (int, int)| r.1), n)
}

pub open spec fn project<A, B>(left: Seq<A>, right: Seq<B>, positions: Seq<(int, int)>)
    -> Seq<(A, B)> {
    positions.map_values(|row: (int, int)| (left[row.0], right[row.1]))
}

proof fn sum_remove<A>(rows: Seq<A>, i: int, f: spec_fn(A) -> nat)
    requires 0 <= i < rows.len(),
    ensures law::sum(rows, f) == law::sum(rows.remove(i), f) + f(rows[i]),
    decreases rows.len(),
{
    if i == rows.len() - 1 {
        assert(rows.remove(i) =~= rows.drop_last());
        assert(rows.last() == rows[i]);
    } else {
        let prior = rows.drop_last();
        sum_remove(prior, i, f);
        assert(rows.remove(i).drop_last() =~= prior.remove(i));
        assert(rows.remove(i).last() == rows.last());
        assert(prior[i] == rows[i]);
    }
}

proof fn sum_permutation<A>(left: Seq<A>, right: Seq<A>, f: spec_fn(A) -> nat)
    requires left.to_multiset() == right.to_multiset(),
    ensures law::sum(left, f) == law::sum(right, f),
    decreases right.len(),
{
    to_multiset_len(left);
    to_multiset_len(right);
    if right.len() > 0 {
        let prior = right.drop_last();
        let v = right.last();
        assert(right[right.len() - 1] == v);
        assert(right.contains(v));
        to_multiset_contains(right, v);
        to_multiset_contains(left, v);
        let i = choose|i: int| 0 <= i < left.len() && left[i] == v;
        sum_remove(left, i, f);
        to_multiset_remove(left, i);
        to_multiset_remove(right, right.len() - 1);
        assert(right.remove(right.len() - 1) =~= prior);
        sum_permutation(left.remove(i), prior, f);
    }
}

proof fn mapped_sum<A, B>(rows: Seq<A>, map: spec_fn(A) -> B, f: spec_fn(B) -> nat)
    ensures law::sum(rows.map_values(map), f) == law::sum(rows, |r: A| f(map(r))),
    decreases rows.len(),
{
    let mapped = rows.map_values(map);
    if rows.len() > 0 {
        let prior = rows.drop_last();
        mapped_sum(prior, map, f);
        assert(mapped.drop_last() =~= prior.map_values(map));
        assert(mapped.last() == map(rows.last()));
    }
}

proof fn projected_column<A, B>(rows: Seq<A>, positions: Seq<(int, int)>,
    pick: spec_fn((int, int)) -> int, map: spec_fn(A) -> B, f: spec_fn(B) -> nat)
    requires permutation(positions.map_values(pick), rows.len()),
    ensures law::sum(rows.map_values(map), f) ==
        law::sum(positions, |p: (int, int)| f(map(rows[pick(p)]))),
{
    let rank = positions.map_values(pick);
    let ordered = identity(rows.len());
    let get = |i: int| rows[i];
    let cost = |i: int| f(map(get(i)));
    sum_permutation(rank, ordered, cost);
    mapped_sum(positions, pick, cost);
    mapped_sum(ordered, get, |a: A| f(map(a)));
    mapped_sum(rows, map, f);
    assert(ordered.map_values(get) =~= rows);
    assert((|i: int| (|a: A| f(map(a)))(get(i))) =~= cost);
    assert((|p: (int, int)| cost(pick(p))) =~=
        (|p: (int, int)| f(map(rows[pick(p)]))));
}

pub proof fn normalized_at<L, R, A, H, E, W>(left: Seq<env::Row<L, H, E>>,
    right: Seq<env::Row<R, H, E>>, plan: Plan<W>, action: A, n: nat)
    requires left.len() == n, right.len() == n, valid(plan, n),
    ensures law::columns(env::tickets(left, action), env::tickets(right, action),
        env::pairs(project(left, right, indices(plan)), action), n),
{
    let order = indices(plan);
    let lpos = |r: (int, int)| r.0;
    let rpos = |r: (int, int)| r.1;
    let tuples = |r: (int, int)| (left[r.0], right[r.1]);
    let lmap = |r: env::Row<L, H, E>| env::ticket(action, r);
    let rmap = |r: env::Row<R, H, E>| env::ticket(action, r);
    let rows = env::pairs(project(left, right, order), action);
    let original_left = env::tickets(left, action);
    let original_right = env::tickets(right, action);
    let both = |r: (int, int)| env::paired(action, tuples(r));
    to_multiset_len(order.map_values(lpos));
    to_multiset_len(identity(n));
    assert(rows =~= order.map_values(both));
    assert(original_left =~= left.map_values(lmap));
    assert(original_right =~= right.map_values(rmap));
    assert forall|f: spec_fn(law::Ticket<L, env::Round<A, H, E>>) -> nat|
        #[trigger] law::sum(original_left, f) ==
            law::sum(rows, |r: law::Pair<L, R, env::Round<A, H, E>>| f(r.0)) by {
        projected_column(left, order, lpos, lmap, f);
        mapped_sum(order, both, |r: law::Pair<L, R, env::Round<A, H, E>>| f(r.0));
        assert((|p: (int, int)| f(lmap(left[lpos(p)]))) =~=
            (|p: (int, int)| (|r: law::Pair<L, R, env::Round<A, H, E>>| f(r.0))(both(p))));
    }
    assert forall|f: spec_fn(law::Ticket<R, env::Round<A, H, E>>) -> nat|
        #[trigger] law::sum(original_right, f) ==
            law::sum(rows, |r: law::Pair<L, R, env::Round<A, H, E>>| f(r.1)) by {
        projected_column(right, order, rpos, rmap, f);
        mapped_sum(order, both, |r: law::Pair<L, R, env::Round<A, H, E>>| f(r.1));
        assert((|p: (int, int)| f(rmap(right[rpos(p)]))) =~=
            (|p: (int, int)| (|r: law::Pair<L, R, env::Round<A, H, E>>| f(r.1))(both(p))));
    }
}

/// Both arms can refine the same witnessed public transport reply. Private
/// delivery and successor support are checked separately for the actual pair.
pub open spec fn routine_agrees<L, R, A, H, E, W>(
    left: Seq<env::Row<L, H, E>>, right: Seq<env::Row<R, H, E>>,
    supported: supported::Support<L, R, env::Round<A, H, E>>,
    h: env::History<A, H, E>, action: A, shared_reply: spec_fn(W) -> H,
    item: Link<W>) -> bool {
    let l = left[item.left];
    let r = right[item.right];
    &&& 0 <= item.left < left.len()
    &&& 0 <= item.right < right.len()
    &&& l.1.host == shared_reply(item.transport)
    &&& r.1.host == shared_reply(item.transport)
    &&& l.1.environment == r.1.environment
    &&& supported(l.0, r.0, h.push(env::Round { action, reply: l.1 }))
}

proof fn retained_prefix<L, R, T>(support: supported::Support<L, R, T>, h: Seq<T>,
    rows: Seq<law::Pair<L, R, T>>, length: nat)
    requires length <= rows.len(),
        forall|i: int| 0 <= i < length ==> supported::retain(support, h, #[trigger] rows[i]),
    ensures supported::kept(support, h, rows) >= length,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        let count = if length < rows.len() { length } else { (length - 1) as nat };
        assert forall|i: int| 0 <= i < count implies
            supported::retain(support, h, #[trigger] prior[i]) by {
            assert(prior[i] == rows[i]);
        }
        retained_prefix(support, h, prior, count);
        if length == rows.len() {
            assert(rows.last() == rows[prior.len() as int]);
            assert(supported::retain(support, h, rows.last()));
        }
    }
}

pub proof fn covered_at<L, R, A, H, E, W>(
    left: Seq<env::Row<L, H, E>>, right: Seq<env::Row<R, H, E>>,
    support: supported::Support<L, R, env::Round<A, H, E>>,
    h: env::History<A, H, E>, action: A, shared_reply: spec_fn(W) -> H, plan: Plan<W>)
    requires forall|i: int| 0 <= i < plan.routine.len() ==>
        routine_agrees(left, right, support, h, action, shared_reply, #[trigger] plan.routine[i]),
    ensures supported::kept(support, h, env::pairs(project(left, right, indices(plan)), action))
        >= plan.routine.len(),
{
    let rows = env::pairs(project(left, right, indices(plan)), action);
    assert forall|i: int| 0 <= i < plan.routine.len() implies
        supported::retain(support, h, #[trigger] rows[i]) by {
        let item = plan.routine[i];
        assert(indices(plan)[i] == (item.left, item.right));
        let l = left[item.left];
        let r = right[item.right];
        assert(l.1 == r.1);
        assert(rows[i] == env::paired(action, (l, r)));
    }
    retained_prefix(support, h, rows, plan.routine.len());
}

pub type Plans<L, R, A, H, E, W> = spec_fn(L, R, env::History<A, H, E>, A) -> Plan<W>;
pub type SharedReply<A, H, E, W> = spec_fn(env::History<A, H, E>, A, W) -> H;

pub open spec fn assemble<L, R, A, H, E, W>(original: env::System<L, R, A, H, E>,
    plans: Plans<L, R, A, H, E, W>) -> env::System<L, R, A, H, E> {
    env::System {
        left: original.left,
        right: original.right,
        support: original.support,
        allowed: original.allowed,
        pair: |l: L, r: R, h: env::History<A, H, E>, a: A|
            project((original.left)(l, h, a), (original.right)(r, h, a), indices(plans(l, r, h, a))),
    }
}

pub open spec fn covered_plan<L, R, A, H, E, W>(original: env::System<L, R, A, H, E>,
    reply: SharedReply<A, H, E, W>, l: L, r: R, h: env::History<A, H, E>, a: A, plan: Plan<W>,
    lower: nat) -> bool {
    &&& plan.routine.len() >= lower
    &&& forall|i: int| 0 <= i < plan.routine.len() ==> routine_agrees(
        (original.left)(l, h, a), (original.right)(r, h, a), original.support, h, a,
        |w: W| reply(h, a, w), #[trigger] plan.routine[i])
}

pub proof fn certificate<L, R, A, H, E, W>(original: env::System<L, R, A, H, E>,
    plans: Plans<L, R, A, H, E, W>, reply: SharedReply<A, H, E, W>,
    n: nat, keep: spec_fn(nat) -> nat, end: nat)
    requires forall|l: L, h: env::History<A, H, E>, a: A| #[trigger] (original.left)(l, h, a).len() == n,
        forall|r: R, h: env::History<A, H, E>, a: A| #[trigger] (original.right)(r, h, a).len() == n,
        forall|l: L, r: R, h: env::History<A, H, E>, a: A| valid(#[trigger] plans(l, r, h, a), n),
        forall|i: nat| 0 < i <= end ==> #[trigger] keep(i) <= n,
        forall|l: L, r: R, h: env::History<A, H, E>, a: A| h.len() < end
            && (original.support)(l, r, h) && (original.allowed)(env::host_view(h), a)
            ==> covered_plan(original, reply, l, r, h, a, #[trigger] plans(l, r, h, a),
                keep((end - h.len()) as nat)),
    ensures ({
        let system = assemble(original, plans);
        &&& system.left == original.left && system.right == original.right
        &&& env::normalized(system, n) && supported::certificate(system, n, keep, end)
    }),
{
    let system = assemble(original, plans);
    assert forall|l: L, r: R, h: env::History<A, H, E>, a: A|
        #[trigger] env::columns_at(system, l, r, h, a, n) by {
        normalized_at((original.left)(l, h, a), (original.right)(r, h, a), plans(l, r, h, a), a, n);
    }
    assert forall|l: L, r: R, h: env::History<A, H, E>, a: A| h.len() < end
        && (system.support)(l, r, h) && (system.allowed)(env::host_view(h), a)
        implies #[trigger] supported::kept(system.support, h, env::pairs((system.pair)(l, r, h, a), a))
            >= keep((end - h.len()) as nat) by {
        let plan = plans(l, r, h, a);
        assert(covered_plan(original, reply, l, r, h, a, plan, keep((end - h.len()) as nat)));
        covered_at((original.left)(l, h, a), (original.right)(r, h, a), original.support, h, a,
            |w: W| reply(h, a, w), plan);
    }
}

pub enum Probe {
    Pending(u64),
    Byte(u64, u8),
}

// The first two rows have the same public reply and different continuations.
// The right table lists them in reverse order. The byte replies are exceptional.
pub proof fn pending_example() {
    broadcast use vstd::multiset::group_multiset_axioms;
    let pending = env::Reply { host: Probe::Pending(71), environment: false };
    let left = seq![(10u64, pending), (11u64, pending),
        (12u64, env::Reply { host: Probe::Byte(71, 3), environment: false })];
    let right = seq![(21u64, pending), (20u64, pending),
        (22u64, env::Reply { host: Probe::Byte(71, 4), environment: false })];
    let plan = Plan {
        routine: seq![Link { left: 0, right: 1, transport: 71u64 },
            Link { left: 1, right: 0, transport: 71u64 }],
        exceptional: seq![(2int, 2int)],
    };
    let support = |l: u64, r: u64, _: env::History<(), Probe, bool>| r as int == l as int + 10;
    let reply = |p: u64| Probe::Pending(p);
    let ids = indices(plan);
    assert(ids =~= seq![(0int, 1int), (1int, 0int), (2int, 2int)]);
    assert(Seq::new(3, |i: int| i) =~= seq![0int, 1int, 2int]);
    assert(ids.map_values(|p: (int, int)| p.0) =~= seq![0int, 1int, 2int]);
    assert(ids.map_values(|p: (int, int)| p.1) =~= seq![1int, 0int, 2int]);
    let empty = Seq::<int>::empty();
    let a = empty.push(0).push(1);
    let b = empty.push(1).push(0);
    to_multiset_build(empty, 0);
    to_multiset_build(empty, 1);
    to_multiset_build(empty.push(0), 1);
    to_multiset_build(empty.push(1), 0);
    assert(a.to_multiset() =~= b.to_multiset());
    to_multiset_build(a, 2);
    to_multiset_build(b, 2);
    assert(a.push(2) =~= seq![0int, 1int, 2int]);
    assert(b.push(2) =~= seq![1int, 0int, 2int]);
    assert(valid(plan, 3));
    assert forall|i: int| 0 <= i < plan.routine.len() implies
        routine_agrees(left, right, support, seq![], (), reply, #[trigger] plan.routine[i]) by {
        assert(i == 0 || i == 1);
    }
    normalized_at(left, right, plan, (), 3);
    covered_at(left, right, support, seq![], (), reply, plan);
}

}
