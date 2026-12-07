//! Derive the largest certified branch reserve from the exact paired tables.
use crate::{adaptive_law as law, branch, envelope as env, host_composition as combined, supported};
use vstd::prelude::*;

verus! {

pub type Reserve<L, R, A, H, E> = branch::Reserve<L, R, env::Round<A, H, E>>;
pub type History<A, H, E> = env::History<A, H, E>;

pub open spec fn greatest(cap: nat, allowed: spec_fn(nat) -> bool) -> nat
    decreases cap,
{
    if cap == 0 || allowed(cap) { cap }
    else { greatest((cap - 1) as nat, allowed) }
}

pub proof fn greatest_valid(cap: nat, allowed: spec_fn(nat) -> bool)
    requires allowed(0),
    ensures greatest(cap, allowed) <= cap, allowed(greatest(cap, allowed)),
        forall|v: nat| v <= cap && #[trigger] allowed(v) ==> v <= greatest(cap, allowed),
    decreases cap,
{
    if cap > 0 && !allowed(cap) {
        let prev = (cap - 1) as nat;
        greatest_valid(prev, allowed);
        assert forall|v: nat| v <= cap && #[trigger] allowed(v) implies v <= greatest(cap, allowed) by {
            assert(v < cap);
            assert(v <= prev);
        }
    }
}

pub open spec fn fits_all<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    reserve: Reserve<L, R, A, H, E>, x: L, y: R, h: History<A, H, E>, rem: nat, v: nat) -> bool
{
    forall|a: A| #[trigger] (system.allowed)(env::host_view(h), a) ==> v <=
        law::sum(env::pairs((system.pair)(x, y, h, a), a),
            branch::credit(system.support, reserve, h, rem))
}

pub type Layer<L, R, A, H, E> = spec_fn(L, R, History<A, H, E>) -> nat;

pub open spec fn next_layer<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    n: nat, d: nat, previous: Layer<L, R, A, H, E>) -> Layer<L, R, A, H, E>
{
    |x: L, y: R, h: History<A, H, E>| {
        let cap = law::volume(n, d);
        if !(system.support)(x, y, h) { cap }
        else {
            let step = |l: L, r: R, v: History<A, H, E>, _: nat| previous(l, r, v);
            greatest(cap, |k| fits_all(system, step, x, y, h, (d - 1) as nat, k))
        }
    }
}

#[verifier::opaque]
pub open spec fn layer<L, R, A, H, E>(system: env::System<L, R, A, H, E>, n: nat, d: nat)
    -> Layer<L, R, A, H, E>
    decreases d,
{
    if d == 0 { |_: L, _: R, _: History<A, H, E>| 1nat }
    else { next_layer(system, n, d, layer(system, n, (d - 1) as nat)) }
}

pub open spec fn best<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    n: nat, x: L, y: R, h: History<A, H, E>, d: nat) -> nat
{
    layer(system, n, d)(x, y, h)
}

pub open spec fn canonical<L, R, A, H, E>(system: env::System<L, R, A, H, E>, n: nat)
    -> Reserve<L, R, A, H, E>
{
    |x, y, h, d| best(system, n, x, y, h, d)
}

proof fn point<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    n: nat, x: L, y: R, h: History<A, H, E>, d: nat)
    ensures best(system, n, x, y, h, d) <= law::volume(n, d),
        d == 0 || !(system.support)(x, y, h) ==> best(system, n, x, y, h, d) == law::volume(n, d),
        d > 0 && (system.support)(x, y, h) ==> ({
            let f = |v: nat| fits_all(system, canonical(system, n), x, y, h, (d - 1) as nat, v);
            &&& f(best(system, n, x, y, h, d))
            &&& forall|v: nat| v <= law::volume(n, d) && #[trigger] f(v)
                ==> v <= best(system, n, x, y, h, d)
        }),
{
    reveal(layer);
    let cap = law::volume(n, d);
    let result = best(system, n, x, y, h, d);
    if d > 0 && (system.support)(x, y, h) {
        let child = (d - 1) as nat;
        let prev = layer(system, n, child);
        let step = |l: L, r: R, v: History<A, H, E>, _: nat| prev(l, r, v);
        let f = |v: nat| fits_all(system, step, x, y, h, child, v);
        let g = |v: nat| fits_all(system, canonical(system, n), x, y, h, child, v);
        assert(layer(system, n, d) == next_layer(system, n, d, prev));
        assert(result == next_layer(system, n, d, prev)(x, y, h));
        assert(result == greatest(cap, f));
        assert(f(0));
        greatest_valid(cap, f);
        assert(result <= cap && f(result));
        assert forall|v: nat| #[trigger] g(v) == f(v) by {
            assert forall|a: A| #[trigger] (system.allowed)(env::host_view(h), a) implies ({
                let ra = env::pairs((system.pair)(x, y, h, a), a);
                law::sum(ra, branch::credit(system.support, step, h, child)) ==
                    law::sum(ra, branch::credit(system.support, canonical(system, n), h, child))
            }) by {
                let f1 = branch::credit(system.support, step, h, child);
                let f2 = branch::credit(system.support, canonical(system, n), h, child);
                assert(f1 =~= f2);
            }
        }
        assert(g(result));
        assert forall|v: nat| v <= cap && #[trigger] g(v) implies v <= result by {
            assert(f(v));
        }
    } else {
        assert(result == cap);
    }
}

pub proof fn certified<L, R, A, H, E>(system: env::System<L, R, A, H, E>, n: nat, end: nat)
    ensures branch::certificate(system, canonical(system, n), n, end),
{
    let reserve = canonical(system, n);
    assert forall|x: L, y: R, h: History<A, H, E>, d: nat| h.len() + d == end
        implies #[trigger] reserve(x, y, h, d) <= law::volume(n, d) by {
        point(system, n, x, y, h, d);
    }
    assert forall|x: L, y: R, h: History<A, H, E>, a: A, d: nat| d > 0 && h.len() + d == end
        && (system.support)(x, y, h) && (system.allowed)(env::host_view(h), a)
        implies #[trigger] branch::allowance(system, reserve, x, y, h, a, d) by {
        point(system, n, x, y, h, d);
        assert(fits_all(system, reserve, x, y, h, (d - 1) as nat, reserve(x, y, h, d)));
    }
}

pub proof fn certify_arm<L, R, C, A, H, E>(arm: combined::Arm<L, R, C, A, H, E>,
    policy: env::Policy<C, A, H>, test: env::Test<C, A, H, E>)
    requires arm.width > 0, combined::counts(arm, policy, test).total > 0,
        env::normalized(arm.system, arm.width),
        forall|row: env::Setup<L, R, C>| #[trigger] arm.starts.contains(row) && row.weight > 0
            ==> env::lawful(policy, row.tape, arm.system.allowed)
                && (arm.system.support)(row.left, row.right, arm.history),
    ensures branch::arm_certificate(arm, canonical(arm.system, arm.width), policy, test),
{
    certified(arm.system, arm.width, arm.history.len() + arm.depth);
}

proof fn sum_monotone<T>(rows: Seq<T>, a: spec_fn(T) -> nat, b: spec_fn(T) -> nat)
    requires forall|i: int| 0 <= i < rows.len() ==> a(#[trigger] rows[i]) <= b(rows[i]),
    ensures law::sum(rows, a) <= law::sum(rows, b),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        assert forall|i: int| 0 <= i < prior.len() implies a(#[trigger] prior[i]) <= b(prior[i]) by {
            assert(prior[i] == rows[i]);
        }
        sum_monotone(prior, a, b);
        assert(rows.last() == rows[rows.len() - 1]);
    }
}

pub proof fn dominates<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    provided: Reserve<L, R, A, H, E>, n: nat, end: nat, x: L, y: R, h: History<A, H, E>, d: nat)
    requires h.len() + d == end, branch::certificate(system, provided, n, end),
    ensures provided(x, y, h, d) <= best(system, n, x, y, h, d),
    decreases d,
{
    point(system, n, x, y, h, d);
    assert(provided(x, y, h, d) <= law::volume(n, d));
    if d > 0 && (system.support)(x, y, h) {
        let child = (d - 1) as nat;
        let v = provided(x, y, h, d);
        let generated = canonical(system, n);
        let current = env::host_view(h);
        assert forall|a: A| #[trigger] (system.allowed)(current, a) implies v <=
            law::sum(env::pairs((system.pair)(x, y, h, a), a),
                branch::credit(system.support, generated, h, child)) by {
            let rows = env::pairs((system.pair)(x, y, h, a), a);
            let q = branch::credit(system.support, provided, h, child);
            let r = branch::credit(system.support, generated, h, child);
            assert(branch::allowance(system, provided, x, y, h, a, d));
            assert forall|i: int| 0 <= i < rows.len() implies q(#[trigger] rows[i]) <= r(rows[i]) by {
                let row = rows[i];
                if supported::retain(system.support, h, row) {
                    let pushed = h.push(row.0.1.unwrap());
                    dominates(system, provided, n, end, row.0.0, row.1.0, pushed, child);
                }
            }
            sum_monotone(rows, q, r);
        }
        assert(fits_all(system, generated, x, y, h, child, v));
        let floor = |k: nat| fits_all(system, generated, x, y, h, child, k);
        assert(floor(v));
        assert(v <= best(system, n, x, y, h, d));
    }
}

pub open spec fn fits_totals(totals: Seq<u64>, count: nat) -> bool {
    forall|i: int| 0 <= i < totals.len() ==> count <= #[trigger] totals[i] as nat
}

// The verifier's mathematical definition searches a bounded natural domain.
// A finite caller with the complete action totals only needs one minimum scan.
pub fn scan(cap: u64, totals: &[u64]) -> (result: u64)
    ensures result as nat == greatest(cap as nat, |v: nat| fits_totals(totals@, v)),
{
    let mut current = cap;
    let mut i = 0;
    while i < totals.len()
        invariant 0 <= i <= totals.len(), current <= cap,
            forall|j: int| 0 <= j < i ==> current <= #[trigger] totals@[j],
            current == cap || exists|j: int| 0 <= j < i && current == #[trigger] totals@[j],
        decreases totals.len() - i,
    {
        let next = totals[i];
        if next < current {
            current = next;
            assert(exists|j: int| 0 <= j < i + 1 && current == #[trigger] totals@[j]) by {
                assert(totals@[i as int] == current);
            }
        }
        i += 1;
    }
    proof {
        let scores = totals@;
        let feasible = |v: nat| fits_totals(scores, v);
        greatest_valid(cap as nat, feasible);
        assert(feasible(current as nat));
        let result = greatest(cap as nat, feasible);
        assert(current as nat <= result);
        if current != cap {
            let j = choose|j: int| 0 <= j < scores.len() && current == #[trigger] scores[j];
            assert(result <= scores[j] as nat);
        }
    }
    current
}

pub open spec fn successor_mass<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    n: nat, x: L, y: R, h: History<A, H, E>, d: nat, a: A) -> nat
{
    law::sum(env::pairs((system.pair)(x, y, h, a), a),
        branch::credit(system.support, canonical(system, n), h, (d - 1) as nat))
}

pub open spec fn covers_scores<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    n: nat, x: L, y: R, h: History<A, H, E>, d: nat, scores: Seq<u64>) -> bool
{
    &&& forall|a: A| (system.allowed)(env::host_view(h), a) ==>
        exists|i: int| 0 <= i < scores.len()
            && (#[trigger] successor_mass(system, n, x, y, h, d, a)) == scores[i] as nat
    &&& forall|i: int| 0 <= i < scores.len() ==>
        exists|a: A| (system.allowed)(env::host_view(h), a)
            && successor_mass(system, n, x, y, h, d, a) == #[trigger] scores[i] as nat
}

pub proof fn finite_scan<L, R, A, H, E>(system: env::System<L, R, A, H, E>,
    n: nat, x: L, y: R, h: History<A, H, E>, d: nat, totals: Seq<u64>)
    requires d > 0, (system.support)(x, y, h), covers_scores(system, n, x, y, h, d, totals),
    ensures greatest(law::volume(n, d), |v: nat| fits_totals(totals, v)) ==
        best(system, n, x, y, h, d),
{
    let cap = law::volume(n, d);
    let r = best(system, n, x, y, h, d);
    let f = |v: nat| fits_totals(totals, v);
    let g = |v: nat| fits_all(system, canonical(system, n), x, y, h, (d - 1) as nat, v);
    assert(f(0));
    greatest_valid(cap, f);
    point(system, n, x, y, h, d);
    let m = greatest(cap, f);
    assert forall|a: A| #[trigger] (system.allowed)(env::host_view(h), a) implies
        m <= law::sum(env::pairs((system.pair)(x, y, h, a), a),
            branch::credit(system.support, canonical(system, n), h, (d - 1) as nat)) by {
        let q = successor_mass(system, n, x, y, h, d, a);
        let i = choose|i: int| 0 <= i < totals.len() && q == totals[i] as nat;
        assert(m <= totals[i] as nat);
    }
    assert(g(m));
    assert(m <= r);
    assert forall|i: int| 0 <= i < totals.len() implies r <= #[trigger] totals[i] as nat by {
        let q = totals[i];
        let a = choose|a: A| (system.allowed)(env::host_view(h), a)
            && successor_mass(system, n, x, y, h, d, a) == q as nat;
        assert(r <= successor_mass(system, n, x, y, h, d, a));
    }
    assert(f(r));
    assert(r <= m);
}

}
