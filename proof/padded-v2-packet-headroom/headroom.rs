//! Exact integer inversion of the original capped five-term application budget.
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_inequality_converse};
use vstd::prelude::*;

verus! {

pub struct Budget {
    pub population: int,
    pub denominator: int,
    pub target: int,
    pub known_packet: int,
    pub real_exterior: int,
    pub ideal_exterior: int,
    pub real_uncovered: int,
    pub ideal_uncovered: int,
}

pub open spec fn valid(b: Budget) -> bool {
    b.population > 0 && b.denominator > 0
    && 0 <= b.target <= b.denominator && 0 <= b.known_packet <= b.denominator
    && 0 <= b.real_exterior <= b.denominator && 0 <= b.ideal_exterior <= b.denominator
    && 0 <= b.real_uncovered <= b.denominator && 0 <= b.ideal_uncovered <= b.denominator
}

pub open spec fn fixed_charge(b: Budget) -> int {
    b.real_exterior + b.ideal_exterior + b.real_uncovered + b.ideal_uncovered
}

pub open spec fn smaller(x: int, y: int) -> int {
    if x <= y { x } else { y }
}

pub open spec fn scaled_cap(b: Budget, bad: int) -> int {
    smaller(
        b.population * b.denominator,
        smaller(b.population * b.known_packet, bad * b.denominator)
            + b.population * fixed_charge(b),
    )
}

pub open spec fn fits(b: Budget, bad: int) -> bool {
    scaled_cap(b, bad) <= b.population * b.target
}

pub open spec fn maximum_bad(b: Budget) -> Option<int> {
    let spare = b.target - fixed_charge(b);
    if b.target == b.denominator {
        Some(b.population)
    } else if spare < 0 {
        None
    } else if b.known_packet <= spare {
        Some(b.population)
    } else {
        Some((b.population * spare) / b.denominator)
    }
}

proof fn floor_count(count: int, d: int, total: int)
    requires d > 0
    ensures count <= total / d <==> count * d <= total,
{
    lemma_fundamental_div_mod(total, d);
    lemma_mod_bound(total, d);
    let floor = total / d;
    let remainder = total % d;
    assert(floor * d <= total < floor * d + d) by (nonlinear_arith)
        requires total == d * floor + remainder, 0 <= remainder < d;
    if count <= floor {
        lemma_mul_inequality(count, floor, d);
    } else {
        lemma_mul_inequality(floor + 1, count, d);
        assert((floor + 1) * d == floor * d + d) by (nonlinear_arith);
    }
}

pub proof fn exact_count(b: Budget, bad: int)
    requires valid(b), 0 <= bad <= b.population,
    ensures fits(b, bad) <==> match maximum_bad(b) {
        Some(limit) => bad <= limit,
        None => false,
    },
{
    let n = b.population;
    let d = b.denominator;
    let t = b.target;
    let q = b.known_packet;
    let fixed = fixed_charge(b);
    let spare = t - fixed;
    if t == d {
        assert(scaled_cap(b, bad) <= n * d);
    } else {
        lemma_mul_inequality(t + 1, d, n);
        assert(n * (t + 1) == n * t + n) by (nonlinear_arith);
        assert(n * t < n * d);
        assert(n * spare + n * fixed == n * t) by (nonlinear_arith)
            requires spare == t - fixed;
        assert(fits(b, bad)
            <==> n * q <= n * spare || bad * d <= n * spare);
        if spare < 0 {
            lemma_mul_inequality(spare, -1, n);
            lemma_mul_inequality(0, q, n);
            lemma_mul_inequality(0, bad, d);
            assert(n * spare <= -n) by (nonlinear_arith)
                requires spare * n <= -1 * n;
            assert(0 <= n * q && 0 <= bad * d) by (nonlinear_arith)
                requires 0 * n <= q * n, 0 * d <= bad * d;
        } else if q <= spare {
            lemma_mul_inequality(q, spare, n);
            assert(n * q <= n * spare) by (nonlinear_arith)
                requires q * n <= spare * n;
        } else {
            if n * q <= n * spare {
                assert(q * n <= spare * n) by (nonlinear_arith)
                    requires n * q <= n * spare;
                lemma_mul_inequality_converse(q, spare, n);
            }
            floor_count(bad, d, n * spare);
        }
    }
}

pub proof fn maximum_in_domain(b: Budget)
    requires valid(b),
    ensures match maximum_bad(b) {
        Some(limit) => 0 <= limit <= b.population && fits(b, limit)
            && (limit < b.population ==> !fits(b, limit + 1)),
        None => !fits(b, 0),
    },
{
    let n = b.population;
    let d = b.denominator;
    let spare = b.target - fixed_charge(b);
    match maximum_bad(b) {
        Some(limit) => {
            if b.target < d && b.known_packet > spare {
                assert(0 <= spare <= d);
                lemma_mul_inequality(0, spare, n);
                lemma_mul_inequality(spare, d, n);
                assert(0 <= n * spare <= n * d) by (nonlinear_arith)
                    requires 0 * n <= spare * n, spare * n <= d * n;
                floor_count(0, d, n * spare);
                if limit > n {
                    floor_count(n + 1, d, n * spare);
                    assert((n + 1) * d == n * d + d) by (nonlinear_arith);
                }
            }
            exact_count(b, limit);
            if limit < n {
                exact_count(b, limit + 1);
            }
        },
        None => exact_count(b, 0),
    }
}

} // verus!
