//! Lift the X25519 sign-class transfer over the unchanged original tickets.
use crate::variation as law;
use roster::finite as finite;
use vstd::prelude::*;

verus! {

pub type Vote = spec_fn(nat, nat) -> bool;
pub type Votes = spec_fn(nat) -> Vote;

pub struct Counts {
    pub clamped_related: nat,
    pub clamped_independent: nat,
    pub uniform_related: nat,
    pub uniform_independent: nat,
    pub mass: nat,
}

pub open spec fn clamped_pairs() -> nat { law::width() * law::width() }
pub open spec fn uniform_pairs() -> nat { law::classes() * law::classes() }
pub open spec fn allowance() -> int { (clamped_pairs() as int) * 2 * law::pair_missed() }

pub open spec fn preserves_gap(a: Counts) -> bool {
    let n = clamped_pairs() as int;
    let m = uniform_pairs() as int;
    let c = a.clamped_related as int - a.clamped_independent as int;
    let u = a.uniform_related as int - a.uniform_independent as int;
    &&& m * c <= n * u + (allowance() as int) * a.mass
    &&& -m * c <= -n * u + (allowance() as int) * a.mass
}

pub open spec fn one(related: Vote, independent: Vote) -> Counts {
    Counts {
        clamped_related: law::pair_clamped(related),
        clamped_independent: law::pair_clamped(independent),
        uniform_related: law::pair_uniform(related),
        uniform_independent: law::pair_uniform(independent),
        mass: 1,
    }
}

pub open spec fn scale(a: Counts, w: nat) -> Counts {
    Counts {
        clamped_related: w * a.clamped_related,
        clamped_independent: w * a.clamped_independent,
        uniform_related: w * a.uniform_related,
        uniform_independent: w * a.uniform_independent,
        mass: w * a.mass,
    }
}

pub open spec fn total(n: nat, cell: spec_fn(nat) -> Counts) -> Counts {
    Counts {
        clamped_related: finite::sum(n, |i: nat| cell(i).clamped_related),
        clamped_independent: finite::sum(n, |i: nat| cell(i).clamped_independent),
        uniform_related: finite::sum(n, |i: nat| cell(i).uniform_related),
        uniform_independent: finite::sum(n, |i: nat| cell(i).uniform_independent),
        mass: finite::sum(n, |i: nat| cell(i).mass),
    }
}

pub proof fn scale_transfer(a: Counts, w: nat)
    requires preserves_gap(a),
    ensures preserves_gap(scale(a, w)),
{
    let n = clamped_pairs() as int;
    let m = uniform_pairs() as int;
    let c = a.clamped_related as int - a.clamped_independent as int;
    let u = a.uniform_related as int - a.uniform_independent as int;
    let cap = allowance() as int;
    let w = w as int;
    assert(m * (w * c) <= n * (w * u) + cap * (w * a.mass)) by(nonlinear_arith)
        requires m * c <= n * u + cap * a.mass, w >= 0;
    assert(-m * (w * c) <= -n * (w * u) + cap * (w * a.mass)) by(nonlinear_arith)
        requires -m * c <= -n * u + cap * a.mass, w >= 0;
    let b = scale(a, w as nat);
    assert(b.clamped_related as int - b.clamped_independent as int == w * c
        && b.uniform_related as int - b.uniform_independent as int == w * u) by(nonlinear_arith)
        requires c == a.clamped_related as int - a.clamped_independent as int,
            u == a.uniform_related as int - a.uniform_independent as int,
            b.clamped_related == w * a.clamped_related, b.clamped_independent == w * a.clamped_independent,
            b.uniform_related == w * a.uniform_related, b.uniform_independent == w * a.uniform_independent;
}

pub proof fn sum_transfer(n: nat, cell: spec_fn(nat) -> Counts)
    requires forall|i: nat| i < n ==> preserves_gap(#[trigger] cell(i)),
    ensures preserves_gap(total(n, cell)),
    decreases n,
{
    if n > 0 {
        let last = (n - 1) as nat;
        sum_transfer(last, cell);
        let a = total(last, cell);
        let b = cell(last);
        let sum = total(n, cell);
        let m = uniform_pairs() as int;
        let w = clamped_pairs() as int;
        let cap = allowance() as int;
        let a_c = a.clamped_related as int - a.clamped_independent as int;
        let a_u = a.uniform_related as int - a.uniform_independent as int;
        let b_c = b.clamped_related as int - b.clamped_independent as int;
        let b_u = b.uniform_related as int - b.uniform_independent as int;
        assert(m * (a_c + b_c) <= w * (a_u + b_u) + cap * (a.mass + b.mass)) by(nonlinear_arith)
            requires m * a_c <= w * a_u + cap * a.mass, m * b_c <= w * b_u + cap * b.mass;
        assert(-m * (a_c + b_c) <= -w * (a_u + b_u) + cap * (a.mass + b.mass)) by(nonlinear_arith)
            requires -m * a_c <= -w * a_u + cap * a.mass, -m * b_c <= -w * b_u + cap * b.mass;
    } else {
        let z = total(n, cell);
        reveal_with_fuel(finite::sum, 2);
        assert(z.clamped_related == 0 && z.clamped_independent == 0
            && z.uniform_related == 0 && z.uniform_independent == 0 && z.mass == 0);
        assert(preserves_gap(z));
    }
}

pub open spec fn weighted_cell(weights: spec_fn(nat) -> nat, related: Votes, independent: Votes)
    -> spec_fn(nat) -> Counts
{
    |i: nat| scale(one(related(i), independent(i)), weights(i))
}

pub proof fn weighted_transfer(n: nat, weights: spec_fn(nat) -> nat, related: Votes, independent: Votes)
    ensures ({
        let counts = total(n, weighted_cell(weights, related, independent));
        &&& preserves_gap(counts) && counts.mass == finite::sum(n, weights)
    }),
{
    let cell = weighted_cell(weights, related, independent);
    assert forall|i: nat| i < n implies preserves_gap(#[trigger] cell(i)) by {
        law::transfer_gap(related(i), independent(i));
        let a = one(related(i), independent(i));
        assert(a.clamped_related == law::pair_clamped(related(i))
            && a.clamped_independent == law::pair_clamped(independent(i))
            && a.uniform_related == law::pair_uniform(related(i))
            && a.uniform_independent == law::pair_uniform(independent(i)));
        let c = a.clamped_related as int - a.clamped_independent as int;
        let u = a.uniform_related as int - a.uniform_independent as int;
        let n = clamped_pairs() as int;
        let m = uniform_pairs() as int;
        assert(m * c <= n * u + n * 2 * law::pair_missed());
        assert(-m * c <= -n * u + n * 2 * law::pair_missed());
        assert(allowance() * a.mass == allowance());
        assert(preserves_gap(a));
        scale_transfer(a, weights(i));
    }
    sum_transfer(n, cell);
    let mass = |i: nat| cell(i).mass;
    assert forall|i: nat| i < n implies #[trigger] mass(i) == weights(i) by {
        let w = weights(i);
        assert(mass(i) == w * 1);
    }
    crate::sum_tools::equal(n, mass, weights);
}

} // verus!
