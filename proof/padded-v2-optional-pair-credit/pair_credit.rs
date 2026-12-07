//! Conservative credits for the original optional-ticket by-key pairing.
use crate::{adaptive_law as law, paired_law as paired, ticket_pairing as pairing};
use vstd::prelude::*;

verus! {

pub open spec fn original<L, R, T>(l: Seq<law::Ticket<L, T>>, r: Seq<law::Ticket<R, T>>)
    -> Seq<law::Pair<L, R, T>>
{
    pairing::by_key(l, r, paired::key::<L, T>(), paired::key::<R, T>())
}

pub open spec fn fixed<S, T>(tickets: Seq<law::Ticket<S, T>>, row: T, successor: S) -> bool {
    forall|i: int| 0 <= i < tickets.len() && (#[trigger] tickets[i]).1 == Some(row)
        ==> tickets[i].0 == successor
}

pub open spec fn overlap<L, R, T>(l: Seq<law::Ticket<L, T>>, r: Seq<law::Ticket<R, T>>,
    row: T) -> nat
{
    let x = pairing::count(l, paired::key::<L, T>(), Some(row));
    let y = pairing::count(r, paired::key::<R, T>(), Some(row));
    if x <= y { x } else { y }
}

proof fn sum_agree<X>(xs: Seq<X>, f: spec_fn(X) -> nat, g: spec_fn(X) -> nat)
    requires forall|i: int| 0 <= i < xs.len() ==> f(#[trigger] xs[i]) == g(xs[i]),
    ensures law::sum(xs, f) == law::sum(xs, g),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prefix = xs.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() implies f(#[trigger] prefix[i]) == g(prefix[i]) by {
            assert(prefix[i] == xs[i]);
        }
        sum_agree(prefix, f, g);
        assert(xs.last() == xs[xs.len() - 1]);
    }
}

proof fn zero_at<X>(xs: Seq<X>, f: spec_fn(X) -> nat, i: int)
    requires 0 <= i < xs.len(), law::sum(xs, f) == 0,
    ensures f(xs[i]) == 0,
    decreases xs.len(),
{
    if i == xs.len() - 1 {
        assert(xs[i] == xs.last());
    } else {
        let prefix = xs.drop_last();
        zero_at(prefix, f, i);
        assert(prefix[i] == xs[i]);
    }
}

proof fn exact_matches<L, R, T>(ps: Seq<law::Pair<L, R, T>>, row: T, left: L, right: R)
    requires ({
        let exact = ((left, Some(row)), (right, Some(row)));
        forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).0.1 == Some(row)
            && ps[i].1.1 == Some(row) ==> ps[i] == exact
    }),
    ensures pairing::count(ps, |p: law::Pair<L, R, T>| p, ((left, Some(row)), (right, Some(row))))
        == pairing::matches(ps, paired::key::<L, T>(), paired::key::<R, T>(), Some(row)),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let pre = ps.drop_last();
        let exact = ((left, Some(row)), (right, Some(row)));
        assert forall|i: int| 0 <= i < pre.len() && (#[trigger] pre[i]).0.1 == Some(row)
            && pre[i].1.1 == Some(row) implies pre[i] == exact by { assert(pre[i] == ps[i]); }
        exact_matches(pre, row, left, right);
        assert(ps.last() == ps[ps.len() - 1]);
        assert((ps.last() == exact) == (ps.last().0.1 == Some(row) && ps.last().1.1 == Some(row)));
    }
}

pub proof fn fixed_overlap<L, R, T>(l: Seq<law::Ticket<L, T>>, r: Seq<law::Ticket<R, T>>,
    row: T, left: L, right: R,
)
    requires l.len() == r.len(), fixed(l, row, left), fixed(r, row, right),
    ensures ({
        let ps = original(l, r);
        let exact = ((left, Some(row)), (right, Some(row)));
        &&& (forall|i: int| 0 <= i < ps.len()
            && (#[trigger] ps[i]).0.1 == Some(row) && ps[i].1.1 == Some(row) ==> ps[i] == exact)
        &&& pairing::count(ps, |p: law::Pair<L, R, T>| p, exact) == overlap(l, r, row)
    }),
{
    let ps = original(l, r);
    let l_bad = |t: law::Ticket<L, T>| if t.1 == Some(row) && t.0 != left { 1nat } else { 0nat };
    let r_bad = |t: law::Ticket<R, T>| if t.1 == Some(row) && t.0 != right { 1nat } else { 0nat };
    let l_bad_pair = |p: law::Pair<L, R, T>| l_bad(p.0);
    let r_bad_pair = |p: law::Pair<L, R, T>| r_bad(p.1);
    let l_zero = |_: law::Ticket<L, T>| 0nat;
    let r_zero = |_: law::Ticket<R, T>| 0nat;
    sum_agree(l, l_bad, l_zero);
    sum_agree(r, r_bad, r_zero);
    sum_zero(l, l_zero);
    sum_zero(r, r_zero);
    pairing::by_key_marginals(l, r, paired::key::<L, T>(), paired::key::<R, T>(), l_bad, r_bad);
    paired::at(l, r, l.len(), row);
    let exact = ((left, Some(row)), (right, Some(row)));
    assert forall|i: int| 0 <= i < ps.len()
        && (#[trigger] ps[i]).0.1 == Some(row) && ps[i].1.1 == Some(row) implies ps[i] == exact by {
        zero_at(ps, l_bad_pair, i);
        zero_at(ps, r_bad_pair, i);
    }
    exact_matches(ps, row, left, right);
}

proof fn sum_zero<X>(xs: Seq<X>, f: spec_fn(X) -> nat)
    requires forall|i: int| 0 <= i < xs.len() ==> f(#[trigger] xs[i]) == 0,
    ensures law::sum(xs, f) == 0,
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prefix = xs.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() implies f(#[trigger] prefix[i]) == 0 by {
            assert(prefix[i] == xs[i]);
        }
        sum_zero(prefix, f);
        assert(xs.last() == xs[xs.len() - 1]);
    }
}

pub open spec fn survives<L, R, T>(pairs: law::Pairs<L, R, T>, stop: law::Test<T>,
    history: Seq<T>, width: nat, remaining: nat, p: law::Pair<L, R, T>,
) -> nat {
    (law::volume(width, remaining) - law::edge(pairs, stop, history, width, remaining)(p)) as nat
}

pub proof fn absence_has_zero_credit<L, R, T>(pairs: law::Pairs<L, R, T>, stop: law::Test<T>,
    history: Seq<T>, width: nat, remaining: nat, p: law::Pair<L, R, T>,
)
    requires p.0.1.is_none() || p.1.1.is_none(),
    ensures survives(pairs, stop, history, width, remaining, p) == 0,
{}

pub open spec fn contribution<L, R, T>(p: law::Pair<L, R, T>, row: T, left: L, right: R, child: nat) -> nat {
    if p == ((left, Some(row)), (right, Some(row))) { child } else { 0 }
}

proof fn sum_credit<L, R, T>(xs: Seq<law::Pair<L, R, T>>, row: T, left: L, right: R, child: nat)
    ensures law::sum(xs, |p: law::Pair<L, R, T>| contribution(p, row, left, right, child))
        == pairing::count(xs, |p: law::Pair<L, R, T>| p, ((left, Some(row)), (right, Some(row)))) * child,
    decreases xs.len(),
{
    let same = ((left, Some(row)), (right, Some(row)));
    let identity = |p: law::Pair<L, R, T>| p;
    if xs.len() > 0 {
        let prefix = xs.drop_last();
        sum_credit(prefix, row, left, right, child);
        let n = pairing::count(prefix, identity, same);
        let b = if xs.last() == same { 1nat } else { 0nat };
        assert(n * child + contribution(xs.last(), row, left, right, child) == (n + b) * child)
            by(nonlinear_arith)
            requires b == if xs.last() == same { 1nat } else { 0nat },
                contribution(xs.last(), row, left, right, child) == if xs.last() == same { child } else { 0nat };
    } else {
        assert(0nat * child == 0) by(nonlinear_arith);
    }
}

proof fn sum_bound<X>(xs: Seq<X>, f: spec_fn(X) -> nat, g: spec_fn(X) -> nat)
    requires forall|i: int| 0 <= i < xs.len() ==> f(#[trigger] xs[i]) <= g(xs[i]),
    ensures law::sum(xs, f) <= law::sum(xs, g),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prefix = xs.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() implies f(#[trigger] prefix[i]) <= g(prefix[i]) by {
            assert(prefix[i] == xs[i]);
        }
        sum_bound(prefix, f, g);
        assert(xs.last() == xs[xs.len() - 1]);
    }
}

pub proof fn weighted_credit<L, R, T>(l: Seq<law::Ticket<L, T>>, r: Seq<law::Ticket<R, T>>,
    row: T, left: L, right: R, child: nat, submitted: nat,
    pairs: law::Pairs<L, R, T>, stop: law::Test<T>, history: Seq<T>, width: nat, remaining: nat,
)
    requires l.len() == r.len(), fixed(l, row, left), fixed(r, row, right),
        child <= (law::volume(width, remaining)
            - law::charge(pairs, left, right, stop, history.push(row), width, remaining)) as nat,
        submitted <= overlap(l, r, row) * child,
    ensures ({
        let ps = original(l, r);
        let credit = |p: law::Pair<L, R, T>| contribution(p, row, left, right, child);
        let survival = |p: law::Pair<L, R, T>| survives(pairs, stop, history, width, remaining, p);
        &&& law::sum(ps, credit) == overlap(l, r, row) * child
        &&& submitted <= law::sum(ps, credit)
        &&& law::sum(ps, credit) <= law::sum(ps, survival)
    }),
{
    fixed_overlap(l, r, row, left, right);
    let ps = original(l, r);
    let exact = ((left, Some(row)), (right, Some(row)));
    let credit = |p: law::Pair<L, R, T>| contribution(p, row, left, right, child);
    sum_credit(ps, row, left, right, child);
    assert(law::sum(ps, credit) == overlap(l, r, row) * child);
    let survival = |p: law::Pair<L, R, T>| survives(pairs, stop, history, width, remaining, p);
    assert forall|i: int| 0 <= i < ps.len() implies credit(#[trigger] ps[i]) <= survival(ps[i]) by {
        if ps[i] == exact {
            assert(law::edge(pairs, stop, history, width, remaining)(ps[i]) ==
                law::charge(pairs, left, right, stop, history.push(row), width, remaining));
        }
    }
    sum_bound(ps, credit, survival);
}


pub struct Claim<L, R, T> {
    pub row: T,
    pub left: L,
    pub right: R,
    pub child: nat,
    pub submitted: nat,
}

pub open spec fn unique<L, R, T>(claims: Seq<Claim<L, R, T>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < claims.len() ==> (#[trigger] claims[i]).row != (#[trigger] claims[j]).row
}

pub open spec fn sound<L, R, T>(l: Seq<law::Ticket<L, T>>, r: Seq<law::Ticket<R, T>>,
    pairs: law::Pairs<L, R, T>, stop: law::Test<T>, history: Seq<T>, width: nat, remaining: nat,
    claim: Claim<L, R, T>,
) -> bool {
    &&& fixed(l, claim.row, claim.left) && fixed(r, claim.row, claim.right)
    &&& claim.child <= (law::volume(width, remaining) - law::charge(
        pairs, claim.left, claim.right, stop, history.push(claim.row), width, remaining)) as nat
    &&& claim.submitted <= overlap(l, r, claim.row) * claim.child
}

pub open spec fn claim_credit<L, R, T>(p: law::Pair<L, R, T>, c: Claim<L, R, T>) -> nat {
    contribution(p, c.row, c.left, c.right, c.child)
}

proof fn at_most_one<L, R, T>(claims: Seq<Claim<L, R, T>>, p: law::Pair<L, R, T>, cap: nat)
    requires unique(claims), forall|i: int| 0 <= i < claims.len() ==> claim_credit(p, #[trigger] claims[i]) <= cap,
    ensures law::sum(claims, |c: Claim<L, R, T>| claim_credit(p, c)) <= cap,
    decreases claims.len(),
{
    if claims.len() > 0 {
        let pre = claims.drop_last();
        let last = claims.last();
        let value = |c: Claim<L, R, T>| claim_credit(p, c);
        assert(last == claims[claims.len() - 1]);
        assert(unique(pre)) by {
            assert forall|i: int, j: int| 0 <= i < j < pre.len()
                implies (#[trigger] pre[i]).row != (#[trigger] pre[j]).row by {
                assert(pre[i] == claims[i] && pre[j] == claims[j]);
            }
        }
        assert forall|i: int| 0 <= i < pre.len() implies claim_credit(p, #[trigger] pre[i]) <= cap by {
            assert(pre[i] == claims[i]);
        }
        if value(last) == 0 {
            at_most_one(pre, p, cap);
        } else {
            assert(p.0.1 == Some(last.row));
            assert forall|i: int| 0 <= i < pre.len() implies value(#[trigger] pre[i]) == 0 by {
                assert(pre[i] == claims[i]);
                assert(claims[i].row != claims[claims.len() - 1].row);
            }
            sum_zero(pre, value);
        }
    }
}

proof fn sum_plus<X>(xs: Seq<X>, f: spec_fn(X) -> nat, g: spec_fn(X) -> nat)
    ensures law::sum(xs, |x: X| f(x) + g(x)) == law::sum(xs, f) + law::sum(xs, g),
    decreases xs.len(),
{
    if xs.len() > 0 {
        sum_plus(xs.drop_last(), f, g);
    }
}

proof fn interchange<X, Y>(xs: Seq<X>, ys: Seq<Y>, f: spec_fn(X, Y) -> nat)
    ensures law::sum(xs, |x: X| law::sum(ys, |y: Y| f(x, y)))
        == law::sum(ys, |y: Y| law::sum(xs, |x: X| f(x, y))),
    decreases xs.len(),
{
    let source = |x: X| law::sum(ys, |y: Y| f(x, y));
    let target = |y: Y| law::sum(xs, |x: X| f(x, y));
    if xs.len() > 0 {
        let pre = xs.drop_last();
        let first = |y: Y| law::sum(pre, |x: X| f(x, y));
        let added = |y: Y| f(xs.last(), y);
        let add = |y: Y| first(y) + added(y);
        interchange(pre, ys, f);
        assert forall|i: int| 0 <= i < ys.len() implies target(#[trigger] ys[i]) == add(ys[i]) by {
            reveal_with_fuel(law::sum, 2);
        }
        sum_agree(ys, target, add);
        sum_plus(ys, first, added);
        assert(source(xs.last()) == law::sum(ys, added));
    } else {
        assert forall|i: int| 0 <= i < ys.len() implies target(#[trigger] ys[i]) == 0 by {
            reveal_with_fuel(law::sum, 2);
        }
        sum_zero(ys, target);
    }
}

pub proof fn disjoint_credits<L, R, T>(l: Seq<law::Ticket<L, T>>, r: Seq<law::Ticket<R, T>>,
    claims: Seq<Claim<L, R, T>>, pairs: law::Pairs<L, R, T>, stop: law::Test<T>,
    history: Seq<T>, width: nat, remaining: nat,
)
    requires l.len() == r.len(), unique(claims),
        forall|j: int| 0 <= j < claims.len() ==> sound(l, r, pairs, stop, history, width, remaining, #[trigger] claims[j]),
    ensures law::sum(claims, |c: Claim<L, R, T>| c.submitted) <=
        law::sum(original(l, r), |p: law::Pair<L, R, T>| survives(pairs, stop, history, width, remaining, p)),
{
    let ps = original(l, r);
    let credit = |c: Claim<L, R, T>, p: law::Pair<L, R, T>| claim_credit(p, c);
    let each = |c: Claim<L, R, T>| law::sum(ps, |p: law::Pair<L, R, T>| credit(c, p));
    let submitted = |c: Claim<L, R, T>| c.submitted;
    let used = |p: law::Pair<L, R, T>| law::sum(claims, |c: Claim<L, R, T>| credit(c, p));
    let survival = |p: law::Pair<L, R, T>| survives(pairs, stop, history, width, remaining, p);
    assert forall|j: int| 0 <= j < claims.len() implies submitted(#[trigger] claims[j]) <= each(claims[j]) by {
        let c = claims[j];
        weighted_credit(l, r, c.row, c.left, c.right, c.child, c.submitted, pairs, stop, history, width, remaining);
        let component = |p: law::Pair<L, R, T>| contribution(p, c.row, c.left, c.right, c.child);
        assert(component =~= (|p: law::Pair<L, R, T>| credit(c, p)));
    }
    sum_bound(claims, submitted, each);
    interchange(claims, ps, credit);
    assert forall|i: int| 0 <= i < ps.len() implies used(#[trigger] ps[i]) <= survival(ps[i]) by {
        let p = ps[i];
        assert forall|j: int| 0 <= j < claims.len() implies claim_credit(p, #[trigger] claims[j]) <= survival(p) by {
            let c = claims[j];
            if claim_credit(p, c) != 0 {
                assert(p == ((c.left, Some(c.row)), (c.right, Some(c.row))));
                assert(law::edge(pairs, stop, history, width, remaining)(p) ==
                    law::charge(pairs, c.left, c.right, stop, history.push(c.row), width, remaining));
            }
        }
        at_most_one(claims, p, survival(p));
        let per_claim = |c: Claim<L, R, T>| claim_credit(p, c);
        assert(per_claim =~= (|c: Claim<L, R, T>| credit(c, p)));
        assert(used(p) == law::sum(claims, per_claim));
    }
    sum_bound(ps, used, survival);
}


proof fn sum_constant<X>(xs: Seq<X>, n: nat)
    ensures law::sum(xs, |_: X| n) == xs.len() * n,
    decreases xs.len(),
{
    if xs.len() > 0 {
        let pre = xs.drop_last();
        sum_constant(pre, n);
        assert(pre.len() * n + n == xs.len() * n) by(nonlinear_arith)
            requires xs.len() == pre.len() + 1;
    } else {
        assert(xs.len() * n == 0) by(nonlinear_arith) requires xs.len() == 0;
    }
}

pub proof fn original_action_credit<L, R, T>(l: law::Tickets<L, T>, r: law::Tickets<R, T>,
    left: L, right: R, claims: Seq<Claim<L, R, T>>, stop: law::Test<T>, history: Seq<T>,
    width: nat, remaining: nat,
)
    requires width > 0, !stop(history), unique(claims),
        forall|s: L, h: Seq<T>| #[trigger] l(s, h).len() == width,
        forall|s: R, h: Seq<T>| #[trigger] r(s, h).len() == width,
        forall|j: int| 0 <= j < claims.len() ==> sound(l(left, history), r(right, history),
            paired::couple(l, r), stop, history, width, remaining, #[trigger] claims[j]),
    ensures ({
        let depth = remaining + 1;
        law::sum(claims, |c: Claim<L, R, T>| c.submitted)
            <= (law::volume(width, depth)
                - law::charge(paired::couple(l, r), left, right, stop, history, width, depth)) as nat
    }),
{
    let pairs = paired::couple(l, r);
    let ls = l(left, history);
    let rs = r(right, history);
    let ps = original(ls, rs);
    let loss = law::edge(pairs, stop, history, width, remaining);
    let n = law::volume(width, remaining);
    let keep = |p: law::Pair<L, R, T>| survives(pairs, stop, history, width, remaining, p);
    let unit = |_: law::Pair<L, R, T>| n;
    let sum = |p: law::Pair<L, R, T>| keep(p) + loss(p);
    assert(ls.len() == width && rs.len() == width);
    pairing::by_key_marginals(ls, rs, paired::key::<L, T>(), paired::key::<R, T>(),
        |_: law::Ticket<L, T>| 0nat, |_: law::Ticket<R, T>| 0nat);
    disjoint_credits(ls, rs, claims, pairs, stop, history, width, remaining);
    assert forall|i: int| 0 <= i < ps.len() implies sum(#[trigger] ps[i]) == unit(ps[i]) by {
        let p = ps[i];
        if let (Some(a), Some(b)) = (p.0.1, p.1.1) {
            if a == b {
                paired::compare(l, r, p.0.0, p.1.0, stop, |_: Seq<T>| false,
                    |_: L, _: Seq<T>| false, |_: R, _: Seq<T>| false, history.push(a), width, remaining);
            }
        }
        assert(loss(p) <= n);
    }
    sum_agree(ps, sum, unit);
    sum_plus(ps, keep, loss);
    sum_constant(ps, n);
    assert(pairs(left, right, history) == ps);
    assert(law::sum(ps, loss) == law::charge(pairs, left, right, stop, history, width, remaining + 1));
    assert(law::sum(ps, unit) == law::volume(width, remaining + 1));
}

} // verus!
