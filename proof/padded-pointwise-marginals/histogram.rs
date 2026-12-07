//! Establish complete weighted marginals by comparing their finite histograms.
use crate::{adaptive_law as law, weights as w};
use vstd::prelude::*;

verus! {

pub open spec fn weight_at<X>(rows: w::Weighted<X>, x: X) -> nat {
    w::score(rows, |y: X| if y == x { 1nat } else { 0nat })
}

pub open spec fn covers<X>(keys: Seq<X>, law: w::Weighted<X>) -> bool {
    keys.no_duplicates()
        && forall|i: int| 0 <= i < law.len() ==> keys.contains((#[trigger] law[i]).0)
}

proof fn sum_split<X>(keys: Seq<X>, f: spec_fn(X) -> nat, g: spec_fn(X) -> nat,
    h: spec_fn(X) -> nat)
    requires forall|i: int| 0 <= i < keys.len() ==> #[trigger] h(keys[i]) == f(keys[i]) + g(keys[i]),
    ensures law::sum(keys, h) == law::sum(keys, f) + law::sum(keys, g),
    decreases keys.len(),
{
    if keys.len() > 0 {
        let prior = keys.drop_last();
        assert forall|i: int| 0 <= i < prior.len() implies #[trigger] h(prior[i]) == f(prior[i]) + g(prior[i]) by {
            assert(prior[i] == keys[i]);
        }
        sum_split(prior, f, g, h);
        assert(keys.last() == keys[keys.len() - 1]);
    }
}

proof fn key_once<X>(keys: Seq<X>, key: X, count: nat)
    requires keys.no_duplicates(),
    ensures law::sum(keys, |x: X| if x == key { count } else { 0nat })
        == if keys.contains(key) { count } else { 0nat },
    decreases keys.len(),
{
    if keys.len() > 0 {
        let prior = keys.drop_last();
        assert(prior.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < j < prior.len() implies prior[i] != prior[j] by {
                assert(prior[i] == keys[i] && prior[j] == keys[j]);
            }
        }
        key_once(prior, key, count);
        assert(keys.last() == keys[keys.len() - 1]);
        assert(keys.contains(key) <==> prior.contains(key) || keys.last() == key) by {
            if keys.contains(key) {
                let i = choose|i: int| 0 <= i < keys.len() && keys[i] == key;
                if i < prior.len() { assert(prior[i] == key); }
            }
            if prior.contains(key) {
                let i = choose|i: int| 0 <= i < prior.len() && prior[i] == key;
                assert(keys[i] == key);
            }
        }
        if keys.last() == key && prior.contains(key) {
            let i = choose|i: int| 0 <= i < prior.len() && prior[i] == key;
            assert(keys[i] == keys[keys.len() - 1]);
            assert(false);
        }
    }
}

pub proof fn from_counts<X>(keys: Seq<X>, rows: w::Weighted<X>, test: spec_fn(X) -> nat)
    requires covers(keys, rows),
    ensures w::score(rows, test) == law::sum(keys, |x: X| weight_at(rows, x) * test(x)),
    decreases rows.len(),
{
    let h = |x: X| weight_at(rows, x) * test(x);
    if rows.len() > 0 {
        let prior = rows.drop_last();
        let last = rows.last();
        let f = |x: X| weight_at(prior, x) * test(x);
        let g = |x: X| if x == last.0 { last.1 * test(last.0) } else { 0nat };
        assert(covers(keys, prior)) by {
            assert forall|i: int| 0 <= i < prior.len() implies keys.contains((#[trigger] prior[i]).0) by {
                assert(prior[i] == rows[i]);
            }
        }
        from_counts(keys, prior, test);
        assert(last == rows[rows.len() - 1]);
        assert(keys.contains(last.0));
        key_once(keys, last.0, last.1 * test(last.0));
        assert forall|i: int| 0 <= i < keys.len() implies #[trigger] h(keys[i]) == f(keys[i]) + g(keys[i]) by {
            let k = keys[i];
            if k == last.0 {
                let a = weight_at(prior, k);
                let v = test(k);
                assert(weight_at(rows, k) == a + last.1);
                assert((a + last.1) * v == a * v + last.1 * v) by(nonlinear_arith);
            } else {
                assert(weight_at(rows, k) == weight_at(prior, k));
            }
        }
        sum_split(keys, f, g, h);
    } else {
        let z = |_: X| 0nat;
        assert forall|x: X| #[trigger] h(x) == 0nat by {
            assert(weight_at(rows, x) == 0);
            assert(h(x) == 0) by(nonlinear_arith) requires weight_at(rows,x) == 0, h(x) == weight_at(rows,x) * test(x);
        }
        assert(h =~= z);
        key_once(keys, arbitrary::<X>(), 0);
        assert((|x: X| if x == arbitrary::<X>() { 0nat } else { 0nat }) =~= z);
    }
}

proof fn scale_sum<X>(keys: Seq<X>, f: spec_fn(X) -> nat, v: nat)
    ensures law::sum(keys, |x: X| v * f(x)) == v * law::sum(keys, f),
    decreases keys.len(),
{
    if keys.len() > 0 {
        let prior = keys.drop_last();
        scale_sum(prior, f, v);
        let a = law::sum(prior, f);
        let b = f(keys.last());
        assert(v * a + v * b == v * (a + b)) by(nonlinear_arith);
    } else {
        assert(v * law::sum(keys, f) == 0) by(nonlinear_arith) requires law::sum(keys, f) == 0;
    }
}

pub proof fn same_rational_law<X>(keys: Seq<X>, l: w::Weighted<X>, r: w::Weighted<X>)
    requires covers(keys, l), covers(keys, r),
        forall|i: int| 0 <= i < keys.len() ==> weight_at(l, #[trigger] keys[i]) * w::mass(r)
            == weight_at(r, keys[i]) * w::mass(l),
    ensures forall|f: spec_fn(X) -> nat| #[trigger] w::score(l, f) * w::mass(r)
        == w::score(r, f) * w::mass(l),
{
    let ml = w::mass(l);
    let mr = w::mass(r);
    assert forall|f: spec_fn(X) -> nat| #[trigger] w::score(l, f) * w::mass(r)
        == w::score(r, f) * w::mass(l) by {
        from_counts(keys, l, f);
        from_counts(keys, r, f);
        let left = |x: X| weight_at(l, x) * f(x);
        let right = |x: X| weight_at(r, x) * f(x);
        scale_sum(keys, left, mr);
        scale_sum(keys, right, ml);
        let lp = |x: X| mr * left(x);
        let rp = |x: X| ml * right(x);
        assert(keys.map_values(lp) =~= keys.map_values(rp)) by {
            assert forall|i: int| 0 <= i < keys.len() implies
                keys.map_values(lp)[i] == keys.map_values(rp)[i] by {
                let x = keys[i];
                let a = weight_at(l, x);
                let b = weight_at(r, x);
                let v = f(x);
                assert(mr * (a * v) == ml * (b * v)) by(nonlinear_arith)
                    requires a * mr == b * ml;
            }
        }
        view_sum(keys, lp);
        view_sum(keys, rp);
        assert(mr * w::score(l, f) == ml * w::score(r, f));
        vstd::arithmetic::mul::lemma_mul_is_commutative(mr as int, w::score(l,f) as int);
        vstd::arithmetic::mul::lemma_mul_is_commutative(ml as int, w::score(r,f) as int);
    }
}

proof fn view_sum<X>(rows: Seq<X>, cost: spec_fn(X) -> nat)
    ensures law::sum(rows, cost) == law::sum(rows.map_values(cost), |v: nat| v),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        view_sum(prior, cost);
        let vals = rows.map_values(cost);
        assert(vals.drop_last() =~= prior.map_values(cost));
        assert(vals.last() == cost(rows.last()));
    }
}

pub open spec fn project<X, Y>(population: w::Weighted<X>, f: spec_fn(X) -> Y) -> w::Weighted<Y> {
    population.map_values(|x: (X, nat)| (f(x.0), x.1))
}

proof fn project_score<X, Y>(population: w::Weighted<X>, f: spec_fn(X) -> Y, cost: spec_fn(Y) -> nat)
    ensures w::mass(project(population, f)) == w::mass(population),
        w::score(project(population, f), cost) == w::score(population, |x: X| cost(f(x))),
    decreases population.len(),
{
    let dest = project(population, f);
    if population.len() > 0 {
        let prior = population.drop_last();
        project_score(prior, f, cost);
        assert(dest.drop_last() =~= project(prior, f));
        assert(dest.last() == (f(population.last().0), population.last().1));
    }
}

pub open spec fn checked<X>(keys: Seq<X>, l: w::Weighted<X>, r: w::Weighted<X>) -> bool {
    &&& covers(keys, l)
    &&& covers(keys, r)
    &&& forall|i: int| 0 <= i < keys.len() ==> weight_at(l, #[trigger] keys[i]) * w::mass(r)
            == weight_at(r, keys[i]) * w::mass(l)
}

pub proof fn checked_pair<L, R>(lkeys: Seq<L>, rkeys: Seq<R>,
    l: w::Weighted<L>, r: w::Weighted<R>, pair: w::Weighted<(L, R)>)
    requires checked(lkeys, l, project(pair, |p: (L, R)| p.0)),
        checked(rkeys, r, project(pair, |p: (L, R)| p.1)),
    ensures w::laws_match(l, r, pair),
{
    let take_left = |p: (L, R)| p.0;
    let take_right = |p: (L, R)| p.1;
    let left = project(pair, take_left);
    let right = project(pair, take_right);
    same_rational_law(lkeys, l, left);
    same_rational_law(rkeys, r, right);
    assert forall|f: spec_fn(L) -> nat| #[trigger] w::score(l, f) * w::mass(pair)
        == w::score(pair, |p: (L, R)| f(p.0)) * w::mass(l) by {
        assert(w::score(l, f) * w::mass(left) == w::score(left, f) * w::mass(l));
        project_score(pair, take_left, f);
        assert((|p: (L, R)| f(take_left(p))) =~= (|p: (L, R)| f(p.0)));
    }
    assert forall|f: spec_fn(R) -> nat| #[trigger] w::score(r, f) * w::mass(pair)
        == w::score(pair, |p: (L, R)| f(p.1)) * w::mass(r) by {
        assert(w::score(r, f) * w::mass(right) == w::score(right, f) * w::mass(r));
        project_score(pair, take_right, f);
        assert((|p: (L, R)| f(take_right(p))) =~= (|p: (L, R)| f(p.1)));
    }
}

}
