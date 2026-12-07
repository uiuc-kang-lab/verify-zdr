//! Normalize integer-weighted conditional laws without changing their probabilities.
use crate::{adaptive_law as law, branch, envelope as env};
use vstd::arithmetic::mul::{lemma_mul_is_associative, lemma_mul_is_commutative,
    lemma_mul_equality_converse, lemma_mul_is_distributive_add_other_way};
use vstd::prelude::*;

verus! {

pub type Weighted<X> = Seq<(X, nat)>;

pub open spec fn mass<X>(rows: Weighted<X>) -> nat {
    law::sum(rows, |row: (X, nat)| row.1)
}

pub open spec fn score<X>(rows: Weighted<X>, f: spec_fn(X) -> nat) -> nat {
    law::sum(rows, |row: (X, nat)| row.1 * f(row.0))
}

pub open spec fn expand<X>(rows: Weighted<X>, scale: nat) -> Seq<X>
    decreases rows.len(),
{
    if rows.len() == 0 { seq![] }
    else {
        let row = rows.last();
        expand(rows.drop_last(), scale) + Seq::new(scale * row.1, |_: int| row.0)
    }
}

proof fn concat_sum<X>(a: Seq<X>, b: Seq<X>, f: spec_fn(X) -> nat)
    ensures law::sum(a + b, f) == law::sum(a, f) + law::sum(b, f),
    decreases b.len(),
{
    if b.len() > 0 {
        let prior = b.drop_last();
        concat_sum(a, prior, f);
        assert((a + b).drop_last() =~= a + prior);
        assert((a + b).last() == b.last());
    } else {
        assert(a + b =~= a);
    }
}

proof fn repeated_sum<X>(row: X, length: nat, f: spec_fn(X) -> nat)
    ensures law::sum(Seq::new(length, |_: int| row), f) == length * f(row),
    decreases length,
{
    let rows = Seq::new(length, |_: int| row);
    if length > 0 {
        let prior = (length - 1) as nat;
        repeated_sum(row, prior, f);
        assert(rows.drop_last() =~= Seq::new(prior, |_: int| row));
        assert(rows.last() == row);
        lemma_mul_is_distributive_add_other_way(f(row) as int, prior as int, 1);
    } else {
        assert(length * f(row) == 0) by(nonlinear_arith) requires length == 0;
    }
}

pub proof fn expands_exactly<X>(rows: Weighted<X>, scale: nat, f: spec_fn(X) -> nat)
    ensures expand(rows, scale).len() == scale * mass(rows),
        law::sum(expand(rows, scale), f) == scale * score(rows, f),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        let row = rows.last();
        let repeat = Seq::new(scale * row.1, |_: int| row.0);
        expands_exactly(prior, scale, f);
        repeated_sum(row.0, scale * row.1, f);
        concat_sum(expand(prior, scale), repeat, f);
        assert(scale * row.1 * f(row.0) == scale * (row.1 * f(row.0))) by(nonlinear_arith);
        assert(scale * mass(prior) + scale * row.1 == scale * mass(rows))
            by(nonlinear_arith) requires mass(rows) == mass(prior) + row.1;
        assert(scale * score(prior, f) + scale * (row.1 * f(row.0)) == scale * score(rows, f))
            by(nonlinear_arith) requires score(rows, f) == score(prior, f) + row.1 * f(row.0);
    } else {
        assert(scale * mass(rows) == 0 && scale * score(rows, f) == 0)
            by(nonlinear_arith) requires mass(rows) == 0, score(rows, f) == 0;
    }
}

pub open spec fn laws_match<L, R>(l: Weighted<L>, r: Weighted<R>, joint: Weighted<(L, R)>) -> bool {
    &&& forall|f: spec_fn(L) -> nat| #[trigger] score(l, f) * mass(joint) ==
        score(joint, |p: (L, R)| f(p.0)) * mass(l)
    &&& forall|f: spec_fn(R) -> nat| #[trigger] score(r, f) * mass(joint) ==
        score(joint, |p: (L, R)| f(p.1)) * mass(r)
}

proof fn rescale(x: nat, y: nat, a: nat, b: nat, sa: nat, sb: nat, n: nat)
    requires b > 0, x * b == y * a, sa * a == n, sb * b == n,
    ensures sa * x == sb * y,
{
    lemma_mul_is_associative(sa as int, x as int, b as int);
    lemma_mul_is_associative(sa as int, y as int, a as int);
    lemma_mul_is_commutative(sa as int, y as int);
    lemma_mul_is_associative(y as int, sa as int, a as int);
    lemma_mul_is_commutative(y as int, sb as int);
    lemma_mul_is_associative(sb as int, y as int, b as int);
    lemma_mul_is_associative(y as int, sb as int, b as int);
    assert((sa * x) * b == (sb * y) * b);
    lemma_mul_is_commutative((sa * x) as int, b as int);
    lemma_mul_is_commutative((sb * y) as int, b as int);
    lemma_mul_equality_converse(b as int, (sa * x) as int, (sb * y) as int);
}

pub proof fn scaled_columns<L, R>(l: Weighted<L>, r: Weighted<R>, joint: Weighted<(L, R)>,
    sl: nat, sr: nat, sj: nat, n: nat)
    requires n > 0, sl * mass(l) == n, sr * mass(r) == n, sj * mass(joint) == n,
        laws_match(l, r, joint),
    ensures law::columns(expand(l, sl), expand(r, sr), expand(joint, sj), n),
{
    let ml = mass(l);
    let mr = mass(r);
    let mj = mass(joint);
    assert(mj > 0) by(nonlinear_arith) requires sj * mj == n, n > 0;
    expands_exactly(l, sl, |_: L| 0nat);
    expands_exactly(r, sr, |_: R| 0nat);
    expands_exactly(joint, sj, |_: (L, R)| 0nat);
    assert forall|f: spec_fn(L) -> nat| #[trigger] law::sum(expand(l, sl), f)
        == law::sum(expand(joint, sj), |p: (L, R)| f(p.0)) by {
        let g = |p: (L, R)| f(p.0);
        expands_exactly(l, sl, f);
        expands_exactly(joint, sj, g);
        assert(score(l, f) * mj == score(joint, g) * ml);
        rescale(score(l, f), score(joint, g), ml, mj, sl, sj, n);
    }
    assert forall|f: spec_fn(R) -> nat| #[trigger] law::sum(expand(r, sr), f)
        == law::sum(expand(joint, sj), |p: (L, R)| f(p.1)) by {
        let g = |p: (L, R)| f(p.1);
        expands_exactly(r, sr, f);
        expands_exactly(joint, sj, g);
        assert(score(r, f) * mj == score(joint, g) * mr);
        rescale(score(r, f), score(joint, g), mr, mj, sr, sj, n);
    }
}

proof fn mapped_sum<X, Y>(rows: Seq<X>, map: spec_fn(X) -> Y, f: spec_fn(Y) -> nat)
    ensures law::sum(rows.map_values(map), f) == law::sum(rows, |x: X| f(map(x))),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        mapped_sum(prior, map, f);
        let output = rows.map_values(map);
        assert(output.drop_last() =~= prior.map_values(map));
        assert(output.last() == map(rows.last()));
    }
}

pub proof fn columns_map<L, R, A, B>(l: Seq<L>, r: Seq<R>, pair: Seq<(L, R)>, n: nat,
    left: spec_fn(L) -> A, right: spec_fn(R) -> B)
    requires law::columns(l, r, pair, n),
    ensures law::columns(l.map_values(left), r.map_values(right),
        pair.map_values(|p: (L, R)| (left(p.0), right(p.1))), n),
{
    let both = |p: (L, R)| (left(p.0), right(p.1));
    let p = pair.map_values(both);
    assert forall|f: spec_fn(A) -> nat| #[trigger] law::sum(l.map_values(left), f)
        == law::sum(p, |x: (A, B)| f(x.0)) by {
        let mapped = |x: L| f(left(x));
        let comp = |x: (A, B)| f(x.0);
        mapped_sum(l, left, f);
        mapped_sum(pair, both, comp);
        assert((|x: (L, R)| mapped(x.0)) =~= (|x: (L, R)| comp(both(x))));
    }
    assert forall|f: spec_fn(B) -> nat| #[trigger] law::sum(r.map_values(right), f)
        == law::sum(p, |x: (A, B)| f(x.1)) by {
        let mapped = |x: R| f(right(x));
        let comp = |x: (A, B)| f(x.1);
        mapped_sum(r, right, f);
        mapped_sum(pair, both, comp);
        assert((|x: (L, R)| mapped(x.1)) =~= (|x: (L, R)| comp(both(x))));
    }
}

pub type History<A, H, E> = env::History<A, H, E>;
pub type Column<S, A, H, E> = spec_fn(S, History<A, H, E>, A) -> Weighted<env::Row<S, H, E>>;
pub type Coupling<L, R, A, H, E> =
    spec_fn(L, R, History<A, H, E>, A) -> Weighted<env::Pair<L, R, H, E>>;

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Laws<L, R, A, H, E> {
    pub left: Column<L, A, H, E>,
    pub right: Column<R, A, H, E>,
    pub pair: Coupling<L, R, A, H, E>,
    pub left_scale: spec_fn(L, History<A, H, E>, A) -> nat,
    pub right_scale: spec_fn(R, History<A, H, E>, A) -> nat,
    pub pair_scale: spec_fn(L, R, History<A, H, E>, A) -> nat,
    pub support: spec_fn(L, R, History<A, H, E>) -> bool,
    pub allowed: spec_fn(env::HostView<A, H>, A) -> bool,
}

pub open spec fn system<L, R, A, H, E>(source: Laws<L, R, A, H, E>) -> env::System<L, R, A, H, E> {
    env::System {
        left: |l, h, a| expand((source.left)(l, h, a), (source.left_scale)(l, h, a)),
        right: |r, h, a| expand((source.right)(r, h, a), (source.right_scale)(r, h, a)),
        pair: |l, r, h, a| expand((source.pair)(l, r, h, a), (source.pair_scale)(l, r, h, a)),
        support: source.support,
        allowed: source.allowed,
    }
}

pub open spec fn ready<L, R, A, H, E>(source: Laws<L, R, A, H, E>,
    l: L, r: R, h: History<A, H, E>, a: A, n: nat) -> bool {
    let left = (source.left)(l, h, a);
    let right = (source.right)(r, h, a);
    let pair = (source.pair)(l, r, h, a);
    &&& (source.left_scale)(l, h, a) * mass(left) == n
    &&& (source.right_scale)(r, h, a) * mass(right) == n
    &&& (source.pair_scale)(l, r, h, a) * mass(pair) == n
    &&& laws_match(left, right, pair)
}

pub proof fn normalized<L, R, A, H, E>(source: Laws<L, R, A, H, E>, n: nat)
    requires n > 0, forall|l: L, r: R, h: History<A, H, E>, a: A| #[trigger] ready(source, l, r, h, a, n),
    ensures env::normalized(system(source), n),
{
    let dest = system(source);
    assert forall|l: L, r: R, h: History<A, H, E>, a: A|
        #[trigger] env::columns_at(dest, l, r, h, a, n) by {
        assert(ready(source, l, r, h, a, n));
        let left = (dest.left)(l, h, a);
        let right = (dest.right)(r, h, a);
        let pair = (dest.pair)(l, r, h, a);
        let lmap = |row: env::Row<L, H, E>| env::ticket(a, row);
        let rmap = |row: env::Row<R, H, E>| env::ticket(a, row);
        scaled_columns((source.left)(l, h, a), (source.right)(r, h, a), (source.pair)(l, r, h, a),
            (source.left_scale)(l, h, a), (source.right_scale)(r, h, a), (source.pair_scale)(l, r, h, a), n);
        columns_map(left, right, pair, n, lmap, rmap);
        assert(env::tickets(left, a) =~= left.map_values(lmap));
        assert(env::tickets(right, a) =~= right.map_values(rmap));
        assert(env::pairs(pair, a) =~= pair.map_values(|p: env::Pair<L, R, H, E>| (lmap(p.0), rmap(p.1))));
    }
}

pub open spec fn compact_credit<L, R, A, H, E>(source: Laws<L, R, A, H, E>,
    reserve: branch::Reserve<L, R, env::Round<A, H, E>>, l: L, r: R,
    h: History<A, H, E>, a: A, remaining: nat) -> nat
{
    let credit = branch::credit(source.support, reserve, h, remaining);
    (source.pair_scale)(l, r, h, a) * score((source.pair)(l, r, h, a),
        |row: env::Pair<L, R, H, E>| credit(env::paired(a, row)))
}

pub proof fn same_branch_credit<L, R, A, H, E>(source: Laws<L, R, A, H, E>,
    reserve: branch::Reserve<L, R, env::Round<A, H, E>>, l: L, r: R,
    h: History<A, H, E>, a: A, remaining: nat)
    ensures compact_credit(source, reserve, l, r, h, a, remaining) ==
        law::sum(env::pairs((system(source).pair)(l, r, h, a), a),
            branch::credit(source.support, reserve, h, remaining)),
{
    let pair = (source.pair)(l, r, h, a);
    let scale = (source.pair_scale)(l, r, h, a);
    let credit = branch::credit(source.support, reserve, h, remaining);
    let map = |row: env::Pair<L, R, H, E>| env::paired(a, row);
    let cost = |row: env::Pair<L, R, H, E>| credit(map(row));
    let original_cost = |row: env::Pair<L, R, H, E>| credit(env::paired(a, row));
    assert(cost =~= original_cost);
    assert(compact_credit(source, reserve, l, r, h, a, remaining) == scale * score(pair, original_cost));
    let expanded = expand(pair, scale);
    assert((system(source).pair)(l, r, h, a) == expanded);
    assert(env::pairs(expanded, a) =~= expanded.map_values(map));
    mapped_sum(expanded, map, credit);
    expands_exactly(pair, scale, cost);
    assert(law::sum(expanded, cost) == law::sum(env::pairs(expanded, a), credit));
}

}
