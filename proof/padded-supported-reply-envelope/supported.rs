//! Keep a conditional reply ticket only when its complete reply and successor qualify.
use crate::{adaptive_law as law, envelope as env, horizon, tape_law};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_is_distributive_add_other_way};
use vstd::prelude::*;

verus! {

pub type Support<L, R, T> = spec_fn(L, R, Seq<T>) -> bool;

pub open spec fn retain<L, R, T>(supported: Support<L, R, T>, h: Seq<T>,
    row: law::Pair<L, R, T>) -> bool
{
    match (row.0.1, row.1.1) {
        (Some(a), Some(b)) => a == b && supported(row.0.0, row.1.0, h.push(a)),
        _ => false,
    }
}

pub open spec fn kept<L, R, T>(supported: Support<L, R, T>, h: Seq<T>,
    rows: Seq<law::Pair<L, R, T>>) -> nat
{
    law::sum(rows, |r| if retain(supported, h, r) { 1nat } else { 0nat })
}

// The checker sees an injective complete-reply code and a certified successor
// flag. It is an offline input check, separate from the installed host.
#[derive(Clone, Copy)]
pub struct Comparison {
    pub left: Option<u64>,
    pub right: Option<u64>,
    pub certified_successor: bool,
}

pub open spec fn deserves_credit(c: Comparison) -> bool {
    c.left.is_some() && c.left == c.right && c.certified_successor
}

pub open spec fn credits(rows: Seq<Comparison>) -> nat {
    law::sum(rows, |c: Comparison| if deserves_credit(c) { 1nat } else { 0nat })
}

pub fn credit(row: Comparison) -> (out: bool)
    ensures out == deserves_credit(row),
{
    match (row.left, row.right) {
        (Some(l), Some(r)) => l == r && row.certified_successor,
        _ => false,
    }
}

pub fn audit(rows: &[Comparison]) -> (n: usize)
    ensures n == credits(rows@),
{
    let mut n = 0;
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), n <= i, n == credits(rows@.take(i as int)),
        decreases rows.len() - i,
    {
        let row = rows[i];
        if credit(row) {
            n += 1;
        }
        assert(rows@.take(i as int + 1).drop_last() =~= rows@.take(i as int));
        assert(rows@.take(i as int + 1).last() == row);
        i += 1;
    }
    assert(rows@.take(rows.len() as int) =~= rows@);
    n
}

pub open spec fn faithful<L, R, T>(c: Comparison, row: law::Pair<L, R, T>,
    supported: Support<L, R, T>, history: Seq<T>) -> bool
{
    &&& c.left.is_some() == row.0.1.is_some()
    &&& c.right.is_some() == row.1.1.is_some()
    &&& c.left == c.right <==> row.0.1 == row.1.1
    &&& row.0.1 matches Some(reply) ==> (
        c.certified_successor == supported(row.0.0, row.1.0, history.push(reply))
    )
}

pub proof fn audit_refines<L, R, T>(facts: Seq<Comparison>, rows: Seq<law::Pair<L, R, T>>,
    supported: Support<L, R, T>, history: Seq<T>)
    requires facts.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> faithful(#[trigger] facts[i], rows[i], supported, history),
    ensures credits(facts) == kept(supported, history, rows),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let f = facts.drop_last();
        let r = rows.drop_last();
        assert forall |i: int| 0 <= i < r.len() implies
            faithful(#[trigger] f[i], r[i], supported, history) by {
            assert(f[i] == facts[i] && r[i] == rows[i]);
        }
        audit_refines(f, r, supported, history);
        assert(facts.last() == facts[rows.len() - 1] && rows.last() == rows[rows.len() - 1]);
        assert(deserves_credit(facts.last()) == retain(supported, history, rows.last()));
    }
}

pub proof fn equal_reply_needs_supported_successor()
    ensures ({
        let row = ((0u64, Some(7u64)), (1u64, Some(7u64)));
        let support = |l: u64, r: u64, _: Seq<u64>| l == r;
        horizon::agrees(row) && !retain(support, seq![], row)
    }),
{}

proof fn fold<L, R, T>(rows: Seq<law::Pair<L, R, T>>, supported: Support<L, R, T>,
    h: Seq<T>, cost: spec_fn(law::Pair<L, R, T>) -> nat, reserve: nat, total: nat)
    requires forall |row: law::Pair<L, R, T>| rows.contains(row) ==>
        #[trigger] cost(row) + (if retain(supported, h, row) {reserve} else {0nat}) <= total,
    ensures law::sum(rows, cost) + kept(supported, h, rows) * reserve <= rows.len() * total,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        assert forall|row: law::Pair<L, R, T>| prior.contains(row) implies rows.contains(row) by {
            let i = choose|i: int| 0 <= i < prior.len() && prior[i] == row;
            assert(prior.len() < rows.len());
            assert(rows[i] == row);
        }
        fold(prior, supported, h, cost, reserve, total);
        let last = rows.last();
        assert(rows[rows.len() - 1] == last);
        assert(rows.contains(last));
        let e = if retain(supported, h, last) {1nat} else {0nat};
        let carried = kept(supported, h, prior);
        assert(kept(supported, h, rows) == carried + e);
        assert(law::sum(rows, cost) == law::sum(prior, cost) + cost(last));
        lemma_mul_is_distributive_add_other_way(total as int, prior.len() as int, 1);
        lemma_mul_is_distributive_add_other_way(reserve as int, carried as int, e as int);
        assert(rows.len() * total == prior.len() * total + total);
        assert(e * reserve == if retain(supported, h, last) {reserve} else {0nat}) by(nonlinear_arith)
            requires e == if retain(supported, h, last) {1nat} else {0nat};
    } else {
        assert(rows.len() * total == 0 && kept(supported, h, rows) * reserve == 0)
            by(nonlinear_arith) requires rows.len() == 0, kept(supported, h, rows) == 0;
    }
}

proof fn product_le(n: nat, keep: spec_fn(nat) -> nat, d: nat)
    requires forall|i: nat| 0 < i <= d ==> #[trigger] keep(i) <= n,
    ensures horizon::product(keep, d) <= law::volume(n, d),
    decreases d,
{
    if d > 0 {
        let k = (d - 1) as nat;
        product_le(n, keep, k);
        let a = horizon::product(keep, k);
        let b = law::volume(n, k);
        assert(keep(d) * a <= n * b) by(nonlinear_arith)
            requires keep(d) <= n, a <= b, a >= 0, n >= 0;
    }
}

proof fn full_charge_bound<L, R, T>(p: law::Pairs<L, R, T>, x: L, y: R,
    h: Seq<T>, done: law::Test<T>, n: nat, d: nat)
    requires forall|l: L, r: R, v: Seq<T>| #[trigger] p(l, r, v).len() == n,
    ensures law::charge(p, x, y, done, h, n, d) <= law::volume(n, d),
    decreases d,
{
    if d > 0 && !done(h) {
        let k = (d - 1) as nat;
        let rows = p(x, y, h);
        let cost = law::edge(p, done, h, n, k);
        let total = law::volume(n, k);
        assert forall|row: law::Pair<L, R, T>| rows.contains(row) implies #[trigger] cost(row) <= total by {
            if row.0.1.is_some() && row.0.1 == row.1.1 {
                full_charge_bound(p, row.0.0, row.1.0, h.push(row.0.1.unwrap()), done, n, k);
            }
        }
        fold(rows, |_: L, _: R, _: Seq<T>| false, h, cost, 0, total);
    }
}

pub open spec fn covered<L, R, T>(p: law::Pairs<L, R, T>, supported: Support<L, R, T>,
    done: law::Test<T>, keep: spec_fn(nat) -> nat, end: nat) -> bool
{
    forall|x: L, y: R, h: Seq<T>| supported(x, y, h) && !done(h) && h.len() < end
        ==> #[trigger] kept(supported, h, p(x, y, h)) >= keep((end - h.len()) as nat)
}

pub proof fn bounded_charge<L, R, T>(p: law::Pairs<L, R, T>, supported: Support<L, R, T>,
    x: L, y: R, h: Seq<T>, done: law::Test<T>, n: nat, keep: spec_fn(nat) -> nat,
    d: nat, end: nat)
    requires forall|l: L, r: R, v: Seq<T>| #[trigger] p(l, r, v).len() == n,
        forall|i: nat| 0 < i <= d ==> #[trigger] keep(i) <= n,
        supported(x, y, h), h.len() + d == end, covered(p, supported, done, keep, end),
    ensures law::charge(p, x, y, done, h, n, d) + horizon::product(keep, d) <= law::volume(n, d),
    decreases d,
{
    if d > 0 && !done(h) {
        let k = (d - 1) as nat;
        let rows = p(x, y, h);
        let cost = law::edge(p, done, h, n, k);
        let reserve = horizon::product(keep, k);
        let total = law::volume(n, k);
        assert forall |row: law::Pair<L, R, T>| rows.contains(row) implies
            #[trigger] cost(row) + (if retain(supported, h, row) {reserve} else {0nat}) <= total by {
            if row.0.1.is_some() && row.0.1 == row.1.1 {
                let next = h.push(row.0.1.unwrap());
                if retain(supported, h, row) {
                    bounded_charge(p, supported, row.0.0, row.1.0, next, done, n, keep, k, end);
                } else {
                    full_charge_bound(p, row.0.0, row.1.0, next, done, n, k);
                }
            }
        }
        fold(rows, supported, h, cost, reserve, total);
        assert(keep(d) <= kept(supported, h, rows));
        lemma_mul_inequality(keep(d) as int, kept(supported, h, rows) as int, reserve as int);
    } else {
        product_le(n, keep, d);
    }
}

pub open spec fn certificate<L, R, A, H, E>(s: env::System<L, R, A, H, E>, n: nat,
    keep: spec_fn(nat) -> nat, end: nat) -> bool
{
    &&& forall|i: nat| 0 < i <= end ==> #[trigger] keep(i) <= n
    &&& forall|x: L, y: R, h: env::History<A, H, E>, a: A| h.len() < end
        && (s.support)(x, y, h) && (s.allowed)(env::host_view(h), a)
        ==> #[trigger] kept(s.support, h, env::pairs((s.pair)(x, y, h, a), a))
            >= keep((end - h.len()) as nat)
}

pub proof fn all_policies<L, R, C, A, H, E>(s: env::System<L, R, A, H, E>,
    policy: env::Policy<C, A, H>, tape: C, test: env::Test<C, A, H, E>,
    x: L, y: R, h: env::History<A, H, E>, n: nat, keep: spec_fn(nat) -> nat, d: nat)
    requires n > 0, env::normalized(s, n), certificate(s, n, keep, h.len() + d),
        env::lawful(policy, tape, s.allowed), (s.support)(x, y, h),
    ensures ({
        let a = env::votes(s.left, policy, tape, test, x, h, n, d);
        let b = env::votes(s.right, policy, tape, test, y, h, n, d);
        let loss = env::loss(s, policy, tape, x, y, h, n, d);
        &&& a <= b + loss && b <= a + loss
        &&& loss + horizon::product(keep, d) <= law::volume(n, d)
    }),
{
    let left = env::world(s.left, policy, tape);
    let right = env::world(s.right, policy, tape);
    let p = env::joint(s, policy, tape);
    let done = env::stop(policy, tape);
    let final_vote = |v: env::History<A, H, E>| test(tape, v);
    assert forall|l: L, r: R, v: env::History<A, H, E>|
        #[trigger] law::columns(left(l, v), right(r, v), p(l, r, v), n) by {
        let a = env::host_action(policy, tape, v).unwrap_or(arbitrary::<A>());
        assert(env::columns_at(s, l, r, v, a, n));
    }
    assert forall|l: L, r: R, v: env::History<A, H, E>| #[trigger] p(l, r, v).len() == n by {
        assert(law::columns(left(l, v), right(r, v), p(l, r, v), n));
    }
    assert forall|state: L, v: env::History<A, H, E>| #[trigger] left(state, v).len() == n by {
        assert(law::columns(left(state, v), right(y, v), p(state, y, v), n));
    }
    assert forall|state: R, v: env::History<A, H, E>| #[trigger] right(state, v).len() == n by {
        assert(law::columns(left(x, v), right(state, v), p(x, state, v), n));
    }
    let end = h.len() + d;
    assert forall|l: L, r: R, v: env::History<A, H, E>| (s.support)(l, r, v)
        && !done(v) && v.len() < end
        implies #[trigger] kept(s.support, v, p(l, r, v)) >= keep((end - v.len()) as nat) by {
        let a = env::host_action(policy, tape, v).unwrap();
        assert((s.allowed)(env::host_view(v), a));
        assert(kept(s.support, v, env::pairs((s.pair)(l, r, v, a), a)) >= keep((end - v.len()) as nat));
    }
    tape_law::independent(left, x, h, done, final_vote, |_, _| false, n, d);
    tape_law::independent(right, y, h, done, final_vote, |_, _| false, n, d);
    law::stopped(left, right, p, x, y, done, final_vote, |_, _| false, |_, _| false, h, n, d);
    bounded_charge(p, s.support, x, y, h, done, n, keep, d, end);
}

pub proof fn weighted_tapes<L, R, C, A, H, E>(s: env::System<L, R, A, H, E>,
    policy: env::Policy<C, A, H>, test: env::Test<C, A, H, E>,
    rows: Seq<env::Setup<L, R, C>>, h: env::History<A, H, E>,
    n: nat, keep: spec_fn(nat) -> nat, d: nat)
    requires n > 0, env::normalized(s, n), certificate(s, n, keep, h.len() + d),
        forall|row: env::Setup<L, R, C>| #[trigger] rows.contains(row) && row.weight > 0
            ==> env::lawful(policy, row.tape, s.allowed) && (s.support)(row.left, row.right, h),
    ensures ({
        let w = |r: env::Setup<L, R, C>| r.weight;
        let a = env::weighted(rows, w, |r: env::Setup<L, R, C>|
            env::votes(s.left, policy, r.tape, test, r.left, h, n, d));
        let b = env::weighted(rows, w, |r: env::Setup<L, R, C>|
            env::votes(s.right, policy, r.tape, test, r.right, h, n, d));
        let mass = law::sum(rows, w);
        let saved = horizon::product(keep, d);
        let total = law::volume(n, d);
        &&& a + mass * saved <= b + mass * total
        &&& b + mass * saved <= a + mass * total
    }),
    decreases rows.len(),
{
    let w = |r: env::Setup<L, R, C>| r.weight;
    let a = |r: env::Setup<L, R, C>| env::votes(s.left, policy, r.tape, test, r.left, h, n, d);
    let b = |r: env::Setup<L, R, C>| env::votes(s.right, policy, r.tape, test, r.right, h, n, d);
    let saved = horizon::product(keep, d);
    let total = law::volume(n, d);
    if rows.len() > 0 {
        let prior = rows.drop_last();
        assert forall|r: env::Setup<L, R, C>| prior.contains(r) && r.weight > 0
            implies env::lawful(policy, r.tape, s.allowed) && (s.support)(r.left, r.right, h) by {
            let i = choose |i: int| 0 <= i < prior.len() && prior[i] == r;
            assert(rows[i] == r);
            assert(rows.contains(r));
        }
        weighted_tapes(s, policy, test, prior, h, n, keep, d);
        let r = rows.last();
        assert(rows[rows.len() - 1] == r && rows.contains(r));
        let l = a(r);
        let q = b(r);
        let m = r.weight;
        if m > 0 {
            all_policies(s, policy, r.tape, test, r.left, r.right, h, n, keep, d);
            assert(l + saved <= q + total && q + saved <= l + total);
        }
        assert(m * l + m * saved <= m * q + m * total && m * q + m * saved <= m * l + m * total)
            by(nonlinear_arith) requires m == 0 || (l + saved <= q + total && q + saved <= l + total);
        let old = law::sum(prior, w);
        lemma_mul_is_distributive_add_other_way(saved as int, old as int, m as int);
        lemma_mul_is_distributive_add_other_way(total as int, old as int, m as int);
    } else {
        assert(law::sum(rows, w) * saved == 0 && law::sum(rows, w) * total == 0)
            by(nonlinear_arith) requires law::sum(rows, w) == 0;
    }
}

}
