//! Evaluate conditional V2 branch credit without materializing uniform tickets.
use crate::{adaptive_law as law, branch, envelope as env, supported, weights};
use vstd::prelude::*;

verus! {

pub type Edge = (u64, Option<usize>);

pub open spec fn registered(rows: Seq<Edge>, child: Seq<u64>) -> bool {
    forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1.is_some()
        ==> rows[i].1.unwrap() < child.len()
}

pub open spec fn mass(rows: Seq<Edge>) -> nat {
    law::sum(rows, |row: Edge| row.0 as nat)
}

pub open spec fn value(child: Seq<u64>, row: Edge) -> nat {
    if let Some(index) = row.1 { child[index as int] as nat } else { 0 }
}

pub open spec fn credit(rows: Seq<Edge>, child: Seq<u64>) -> nat {
    law::sum(rows, |row: Edge| (row.0 as nat) * value(child, row))
}

fn wide_product(a: u64, b: u64) -> (out: u128)
    ensures out as nat == (a as nat) * (b as nat),
{
    assert((a as nat) * (b as nat) <= u128::MAX) by(nonlinear_arith)
        requires 0 <= a <= u64::MAX, 0 <= b <= u64::MAX,
            u64::MAX as nat * u64::MAX as nat <= u128::MAX;
    (a as u128) * (b as u128)
}

pub fn action_credit(rows: &[Edge], child: &[u64], width: u64, factor: u64) -> (answer: Option<u64>)
    ensures answer matches Some(out) ==> ({
        &&& width > 0 && factor > 0
        &&& (factor as nat) * mass(rows@) == width as nat
        &&& registered(rows@, child@)
        &&& out as nat == (factor as nat) * credit(rows@, child@)
    }),
{
    if width == 0 || factor == 0 { return None; }
    let mut raw_mass = 0u64;
    let mut raw_credit = 0u64;
    let mut i = 0;
    while i < rows.len()
        invariant 0 <= i <= rows.len(),
            raw_mass as nat == mass(rows@.take(i as int)),
            raw_credit as nat == credit(rows@.take(i as int), child@),
            registered(rows@.take(i as int), child@),
        decreases rows.len() - i,
    {
        let row = rows[i];
        let continuation = match row.1 {
            Some(index) => {
                if index >= child.len() { return None; }
                child[index]
            },
            None => 0,
        };
        let contribution = wide_product(row.0, continuation);
        if row.0 > u64::MAX - raw_mass || contribution > (u64::MAX - raw_credit) as u128 {
            return None;
        }
        raw_mass += row.0;
        raw_credit += contribution as u64;
        proof {
            let old = rows@.take(i as int);
            let new = rows@.take(i as int + 1);
            assert(new.drop_last() =~= old);
            assert(new.last() == row);
            assert(new[i as int] == row);
            assert(registered(new, child@)) by {
                assert forall|j: int| 0 <= j < new.len() && (#[trigger] new[j]).1.is_some()
                    implies new[j].1.unwrap() < child@.len() by {
                    if j < i { assert(new[j] == old[j]); }
                }
            }
        }
        i += 1;
    }
    assert(rows@.take(i as int) =~= rows@);
    if wide_product(factor, raw_mass) != width as u128 { return None; }
    let scaled = wide_product(factor, raw_credit);
    if scaled > u64::MAX as u128 { return None; }
    Some(scaled as u64)
}

pub type History<A, H, E> = env::History<A, H, E>;
pub type Reserve<L, R, A, H, E> = branch::Reserve<L, R, env::Round<A, H, E>>;

pub open spec fn conservative<L, R, A, H, E>(rows: Seq<Edge>, child: Seq<u64>,
    source: weights::Laws<L, R, A, H, E>, reserve: Reserve<L, R, A, H, E>,
    l: L, r: R, h: History<A, H, E>, a: A, remaining: nat) -> bool
{
    let joint = (source.pair)(l, r, h, a);
    &&& joint.len() == rows.len()
    &&& registered(rows, child)
    &&& forall|i: int| 0 <= i < rows.len() ==> ({
        let e = #[trigger] rows[i];
        let j = joint[i];
        let ticket = env::paired(a, j.0);
        &&& e.0 as nat == j.1
        &&& value(child, e) <= branch::credit(source.support, reserve, h, remaining)(ticket)
    })
}

proof fn weighted_fold<X>(encoded: Seq<Edge>, child: Seq<u64>,
    original: weights::Weighted<X>, score: spec_fn(X) -> nat)
    requires encoded.len() == original.len(),
        forall|i: int| 0 <= i < encoded.len() ==> ({
            let e = #[trigger] encoded[i];
            &&& e.0 as nat == original[i].1
            &&& value(child, e) <= score(original[i].0)
        }),
    ensures credit(encoded, child) <= weights::score(original, score),
    decreases encoded.len(),
{
    if encoded.len() > 0 {
        let prefix = encoded.drop_last();
        let prior = original.drop_last();
        assert(prefix.len() == prior.len());
        assert forall|i: int| 0 <= i < prefix.len() implies ({
            let e = #[trigger] prefix[i];
            &&& e.0 as nat == prior[i].1
            &&& value(child, e) <= score(prior[i].0)
        }) by {
            assert(prefix[i] == encoded[i] && prior[i] == original[i]);
        }
        weighted_fold(prefix, child, prior, score);
        let e = encoded.last();
        let o = original.last();
        assert(e == encoded[encoded.len() - 1] && o == original[encoded.len() - 1]);
        assert(e.0 as nat == o.1 && value(child, e) <= score(o.0));
        vstd::arithmetic::mul::lemma_mul_inequality(value(child, e) as int, score(o.0) as int, o.1 as int);
        vstd::arithmetic::mul::lemma_mul_is_commutative(o.1 as int, value(child, e) as int);
        vstd::arithmetic::mul::lemma_mul_is_commutative(o.1 as int, score(o.0) as int);
        assert((e.0 as nat) * value(child, e) <= o.1 * score(o.0));
    }
}

pub proof fn qualifies_action<L, R, A, H, E>(rows: Seq<Edge>, child: Seq<u64>, count: nat,
    source: weights::Laws<L, R, A, H, E>, reserve: Reserve<L, R, A, H, E>,
    l: L, r: R, h: History<A, H, E>, a: A, d: nat)
    requires d > 0, conservative(rows, child, source, reserve, l, r, h, a, (d - 1) as nat),
        count == (source.pair_scale)(l, r, h, a) * credit(rows, child),
        reserve(l, r, h, d) <= count,
    ensures branch::allowance(weights::system(source), reserve, l, r, h, a, d),
{
    let k = (d - 1) as nat;
    let credit_row = branch::credit(source.support, reserve, h, k);
    let cost = |j: env::Pair<L, R, H, E>| credit_row(env::paired(a, j));
    let table = (source.pair)(l, r, h, a);
    let factor = (source.pair_scale)(l, r, h, a);
    weighted_fold(rows, child, table, cost);
    vstd::arithmetic::mul::lemma_mul_inequality(credit(rows, child) as int,
        weights::score(table, cost) as int, factor as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(factor as int, credit(rows, child) as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(factor as int, weights::score(table, cost) as int);
    assert(weights::compact_credit(source, reserve, l, r, h, a, k) == factor * weights::score(table, cost));
    assert(count <= weights::compact_credit(source, reserve, l, r, h, a, k));
    weights::same_branch_credit(source, reserve, l, r, h, a, k);
    let system = weights::system(source);
    let ticket = env::pairs((system.pair)(l, r, h, a), a);
    assert(system.support == source.support);
    assert(branch::credit(system.support, reserve, h, k) == credit_row);
    assert(reserve(l, r, h, d) <= law::sum(ticket, credit_row));
}

pub type Evidence<L, R, A, H, E> = spec_fn(L, R, History<A, H, E>, A) -> (Seq<Edge>, Seq<u64>, nat);

pub open spec fn counted<L, R, A, H, E>(source: weights::Laws<L, R, A, H, E>,
    reserve: Reserve<L, R, A, H, E>, evidence: Evidence<L, R, A, H, E>,
    l: L, r: R, h: History<A, H, E>, a: A, d: nat) -> bool
{
    let (rows, child, count) = evidence(l, r, h, a);
    &&& conservative(rows, child, source, reserve, l, r, h, a, (d - 1) as nat)
    &&& count == (source.pair_scale)(l, r, h, a) * credit(rows, child)
    &&& reserve(l, r, h, d) <= count
}

pub proof fn validated<L, R, A, H, E>(source: weights::Laws<L, R, A, H, E>,
    reserve: Reserve<L, R, A, H, E>, evidence: Evidence<L, R, A, H, E>, n: nat, end: nat)
    requires n > 0, branch::fits(reserve, n, end),
        forall|l: L, r: R, h: History<A, H, E>, a: A| #[trigger] weights::ready(source, l, r, h, a, n),
        forall|l: L, r: R, h: History<A, H, E>, a: A, d: nat|
            d > 0 && h.len() + d == end && (source.support)(l, r, h) && (source.allowed)(env::host_view(h), a)
                ==> #[trigger] counted(source, reserve, evidence, l, r, h, a, d),
    ensures env::normalized(weights::system(source), n),
        branch::certificate(weights::system(source), reserve, n, end),
{
    let system = weights::system(source);
    weights::normalized(source, n);
    assert forall|l: L, r: R, h: History<A, H, E>, a: A, d: nat|
        d > 0 && h.len() + d == end && (system.support)(l, r, h) && (system.allowed)(env::host_view(h), a)
            implies #[trigger] branch::allowance(system, reserve, l, r, h, a, d) by {
        assert(counted(source, reserve, evidence, l, r, h, a, d));
        let (rows, child, count) = evidence(l, r, h, a);
        qualifies_action(rows, child, count, source, reserve, l, r, h, a, d);
    }
}

}
