//! Eliminate pairing search when the packet-side transition is fixed.
use crate::{adaptive_law as law, branch, envelope as env};
use vstd::prelude::*;

verus! {

pub type Reserve<L, R, A, H, E> = branch::Reserve<L, R, env::Round<A, H, E>>;

pub open spec fn zip<L, R>(left: Seq<L>, right: Seq<R>) -> Seq<(L, R)> {
    left.map(|i, x| (x, right[i]))
}

proof fn zip_counts<L, R>(left: Seq<L>, right: Seq<R>,
    lcost: spec_fn(L) -> nat, rcost: spec_fn(R) -> nat)
    requires left.len() == right.len(),
    ensures law::sum(zip(left, right), |p: (L, R)| lcost(p.0)) == law::sum(left, lcost),
        law::sum(zip(left, right), |p: (L, R)| rcost(p.1)) == law::sum(right, rcost),
    decreases left.len(),
{
    if left.len() > 0 {
        let l = left.drop_last();
        let r = right.drop_last();
        zip_counts(l, r, lcost, rcost);
        let pairs = zip(left, right);
        assert(pairs.drop_last() =~= zip(l, r));
        assert(pairs.last() == (left.last(), right.last()));
    }
}

pub proof fn zip_columns<L, R>(left: Seq<L>, right: Seq<R>, width: nat)
    requires left.len() == width, right.len() == width,
    ensures law::columns(left, right, zip(left, right), width),
{
    assert forall|f: spec_fn(L) -> nat| #[trigger] law::sum(left, f)
        == law::sum(zip(left, right), |p: (L, R)| f(p.0)) by {
        zip_counts(left, right, f, |_: R| 0nat);
    }
    assert forall|f: spec_fn(R) -> nat| #[trigger] law::sum(right, f)
        == law::sum(zip(left, right), |p: (L, R)| f(p.1)) by {
        zip_counts(left, right, |_: L| 0nat, f);
    }
}

pub open spec fn zipped<L, R, A, H, E>(system: env::System<L, R, A, H, E>) -> env::System<L, R, A, H, E> {
    env::System {
        pair: |x, y, h, a| zip((system.left)(x, h, a), (system.right)(y, h, a)),
        ..system
    }
}

pub open spec fn widths<L, R, A, H, E>(system: env::System<L, R, A, H, E>, n: nat) -> bool {
    &&& forall|x: L, h: env::History<A, H, E>, a: A| #[trigger] (system.left)(x, h, a).len() == n
    &&& forall|y: R, h: env::History<A, H, E>, a: A| #[trigger] (system.right)(y, h, a).len() == n
}

pub proof fn normalized<L, R, A, H, E>(system: env::System<L, R, A, H, E>, n: nat)
    requires widths(system, n),
    ensures env::normalized(zipped(system), n),
{
    let new = zipped(system);
    assert forall|x: L, y: R, h: env::History<A, H, E>, a: A|
        #[trigger] env::columns_at(new, x, y, h, a, n) by {
        let left = (system.left)(x, h, a);
        let right = (system.right)(y, h, a);
        let l = env::tickets(left, a);
        let r = env::tickets(right, a);
        assert(left.len() == n && right.len() == n);
        assert(zip(l, r) =~= env::pairs(zip(left, right), a));
        zip_columns(l, r, n);
    }
}

pub open spec fn constant<T>(rows: Seq<T>, value: T) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> #[trigger] rows[i] == value
}

proof fn zero_exact<T>(rows: Seq<T>, bad: spec_fn(T) -> bool)
    ensures (law::sum(rows, |v: T| if bad(v) { 1nat } else { 0nat }) == 0) <==>
        (forall|i: int| 0 <= i < rows.len() ==> !bad(#[trigger] rows[i])),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        let last = (rows.len() - 1) as int;
        let cost = |v: T| if bad(v) { 1nat } else { 0nat };
        zero_exact(prior, bad);
        assert(rows.last() == rows[last]);
        if law::sum(rows, cost) == 0 {
            assert(law::sum(prior, cost) == 0 && !bad(rows[last]));
            assert forall|i: int| 0 <= i < rows.len() implies !bad(#[trigger] rows[i]) by {
                if i < last { assert(rows[i] == prior[i]); }
            }
        } else {
            if forall|i: int| 0 <= i < rows.len() ==> !bad(#[trigger] rows[i]) {
                assert(!bad(rows[last]));
                assert forall|i: int| 0 <= i < prior.len() implies !bad(#[trigger] prior[i]) by {
                    assert(prior[i] == rows[i]);
                }
                assert(law::sum(prior, cost) == 0);
                assert(false);
            }
        }
    }
}

proof fn replace_right<L, R>(pairs: Seq<(L, R)>, value: R, f: spec_fn((L, R)) -> nat)
    requires forall|i: int| 0 <= i < pairs.len() ==> (#[trigger] pairs[i]).1 == value,
    ensures law::sum(pairs, f) == law::sum(pairs, |p: (L, R)| f((p.0, value))),
    decreases pairs.len(),
{
    if pairs.len() > 0 {
        let prior = pairs.drop_last();
        assert forall|i: int| 0 <= i < prior.len() implies (#[trigger] prior[i]).1 == value by {
            assert(prior[i] == pairs[i]);
        }
        replace_right(prior, value, f);
        assert(pairs.last() == pairs[pairs.len() - 1]);
    }
}

// For any pairing preserving both marginals, the continuation sum is the
// same one-sided sum when the second marginal is supported at one point.
pub proof fn one_sided<L, R>(left: Seq<L>, right: Seq<R>, pairs: Seq<(L, R)>,
    value: R, width: nat, f: spec_fn((L, R)) -> nat)
    requires law::columns(left, right, pairs, width), constant(right, value),
    ensures law::sum(pairs, f) == law::sum(left, |v: L| f((v, value))),
{
    let bad = |v: R| v != value;
    let cost = |v: R| if bad(v) { 1nat } else { 0nat };
    let bad_pair = |p: (L, R)| p.1 != value;
    let pair_cost = |p: (L, R)| if bad_pair(p) { 1nat } else { 0nat };
    zero_exact(right, bad);
    assert(law::sum(right, cost) == 0);
    assert(law::sum(right, cost) == law::sum(pairs, |p: (L, R)| cost(p.1)));
    assert((|p: (L, R)| cost(p.1)) =~= pair_cost);
    zero_exact(pairs, bad_pair);
    replace_right(pairs, value, f);
    let left_cost = |v: L| f((v, value));
    assert(law::sum(left, left_cost) == law::sum(pairs, |p: (L, R)| left_cost(p.0)));
    assert((|p: (L, R)| left_cost(p.0)) =~= (|p: (L, R)| f((p.0, value))));
}

pub open spec fn retained_at<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    reserve: Reserve<L, R, A, H, E>, x: L, row: env::Row<R, H, E>,
    h: env::History<A, H, E>, a: A, d: nat) -> nat
{
    let right = env::ticket(a, row);
    let credit = branch::credit(system.support, reserve, h, (d - 1) as nat);
    law::sum(env::tickets((system.left)(x, h, a), a),
        |left: law::Ticket<L, env::Round<A, H, E>>| credit((left, right)))
}

pub proof fn exact_credit<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    reserve: Reserve<L, R, A, H, E>, x: L, y: R, row: env::Row<R, H, E>,
    h: env::History<A, H, E>, a: A, n: nat, d: nat)
    requires env::columns_at(system, x, y, h, a, n), constant((system.right)(y, h, a), row),
    ensures law::sum(env::pairs((system.pair)(x, y, h, a), a),
        branch::credit(system.support, reserve, h, (d - 1) as nat)) ==
            retained_at(system, reserve, x, row, h, a, d),
{
    let original = (system.right)(y, h, a);
    let right = env::tickets(original, a);
    assert forall|i: int| 0 <= i < right.len() implies #[trigger] right[i] == env::ticket(a, row) by {
        assert(original[i] == row);
    }
    one_sided(env::tickets((system.left)(x, h, a), a), right, env::pairs((system.pair)(x, y, h, a), a),
        env::ticket(a, row), n, branch::credit(system.support, reserve, h, (d - 1) as nat));
}

pub type Next<R, A, H, E> = spec_fn(R, env::History<A, H, E>, A) -> env::Row<R, H, E>;

pub open spec fn local_bound<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    reserve: Reserve<L, R, A, H, E>, next: Next<R, A, H, E>, x: L, y: R,
    h: env::History<A, H, E>, a: A, d: nat) -> bool
{
    let row = next(y, h, a);
    &&& constant((system.right)(y, h, a), row)
    &&& reserve(x, y, h, d) <= retained_at(system, reserve, x, row, h, a, d)
}

pub proof fn branch_certificate<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    reserve: Reserve<L, R, A, H, E>, next: Next<R, A, H, E>, n: nat, end: nat)
    requires widths(system, n), branch::fits(reserve, n, end),
        forall|x: L, y: R, h: env::History<A, H, E>, a: A, d: nat|
            d > 0 && h.len() + d == end && (system.support)(x, y, h)
                && (system.allowed)(env::host_view(h), a)
                ==> #[trigger] local_bound(system, reserve, next, x, y, h, a, d),
    ensures env::normalized(zipped(system), n),
        branch::certificate(zipped(system), reserve, n, end),
{
    normalized(system, n);
    let z = zipped(system);
    assert forall|x: L, y: R, h: env::History<A, H, E>, a: A, d: nat|
        d > 0 && h.len() + d == end && (z.support)(x, y, h) && (z.allowed)(env::host_view(h), a)
        implies #[trigger] branch::allowance(z, reserve, x, y, h, a, d) by {
        assert(local_bound(system, reserve, next, x, y, h, a, d));
        assert(env::columns_at(z, x, y, h, a, n));
        exact_credit(z, reserve, x, y, next(y, h, a), h, a, n, d);
    }
}

}
