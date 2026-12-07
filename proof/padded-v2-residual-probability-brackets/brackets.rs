//! Directed integer-rounding certificates for the finite residual planner.
use crate::{budget, residual};
use vstd::arithmetic::div_mod::{
    lemma_div_by_multiple, lemma_div_is_ordered, lemma_fundamental_div_mod, lemma_mod_bound,
};
use vstd::prelude::*;

verus! {

pub struct Ratio {
    pub num: nat,
    pub den: nat,
}

pub struct Interval {
    pub lower: nat,
    pub upper: nat,
}

pub open spec fn le(a: Ratio, b: Ratio) -> bool {
    a.num * b.den <= b.num * a.den
}

pub open spec fn contains(bounds: Interval, scale: nat, exact: Ratio) -> bool {
    le(Ratio { num: bounds.lower, den: scale }, exact)
        && le(exact, Ratio { num: bounds.upper, den: scale })
}

pub open spec fn product(a: Ratio, b: Ratio) -> Ratio {
    Ratio { num: a.num * b.num, den: a.den * b.den }
}

proof fn transitive(a: Ratio, b: Ratio, c: Ratio)
    requires b.den > 0, le(a, b), le(b, c),
    ensures le(a, c),
{
    assert(a.num * c.den <= c.num * a.den) by(nonlinear_arith)
        requires a.num * b.den <= b.num * a.den,
            b.num * c.den <= c.num * b.den, b.den > 0;
}

proof fn product_order(a: Ratio, b: Ratio, c: Ratio, d: Ratio)
    requires le(a, c), le(b, d),
    ensures le(product(a, b), product(c, d)),
{
    assert((a.num * b.num) * (c.den * d.den) <= (c.num * d.num) * (a.den * b.den))
        by(nonlinear_arith) requires a.num * c.den <= c.num * a.den, b.num * d.den <= d.num * b.den;
}

pub open spec fn rounded(value: nat, divisor: nat) -> Interval {
    Interval { lower: value / divisor, upper: ((value + divisor - 1) as nat) / divisor }
}

pub proof fn round_outward(value: nat, divisor: nat)
    requires divisor > 0,
    ensures rounded(value, divisor).lower * divisor <= value
        <= rounded(value, divisor).upper * divisor,
{
    let adjusted = (value + divisor - 1) as nat;
    let low = rounded(value, divisor).lower;
    let high = rounded(value, divisor).upper;
    lemma_fundamental_div_mod(value as int, divisor as int);
    lemma_mod_bound(value as int, divisor as int);
    lemma_fundamental_div_mod(adjusted as int, divisor as int);
    lemma_mod_bound(adjusted as int, divisor as int);
    let v = value as int;
    let d = divisor as int;
    let x = adjusted as int;
    let p = low as int;
    let q = high as int;
    let r = v % d;
    let u = x % d;
    assert(v == d * p + r);
    assert(x == d * q + u);
    assert(p * d <= v <= q * d) by(nonlinear_arith)
        requires v == d * p + r, x == d * q + u, x == v + d - 1, r >= 0, u < d;
}

pub open spec fn multiply(a: Interval, b: Interval, scale: nat) -> Interval {
    Interval {
        lower: rounded(a.lower * b.lower, scale).lower,
        upper: rounded(a.upper * b.upper, scale).upper,
    }
}

pub proof fn multiply_encloses(a: Interval, b: Interval, scale: nat, x: Ratio, y: Ratio)
    requires scale > 0, contains(a, scale, x), contains(b, scale, y),
    ensures contains(multiply(a, b, scale), scale, product(x, y)),
{
    let lo = Ratio { num: a.lower * b.lower, den: scale * scale };
    let hi = Ratio { num: a.upper * b.upper, den: scale * scale };
    product_order(Ratio { num: a.lower, den: scale }, Ratio { num: b.lower, den: scale }, x, y);
    product_order(x, y, Ratio { num: a.upper, den: scale }, Ratio { num: b.upper, den: scale });
    round_outward(lo.num, scale);
    round_outward(hi.num, scale);
    let out = multiply(a, b, scale);
    assert(lo.den > 0) by(nonlinear_arith) requires scale > 0, lo.den == scale * scale;
    assert(hi.den == lo.den);
    assert(le(Ratio { num: out.lower, den: scale }, lo)) by {
        assert(out.lower * lo.den <= lo.num * scale) by(nonlinear_arith)
            requires out.lower * scale <= lo.num, lo.den == scale * scale;
    }
    assert(le(hi, Ratio { num: out.upper, den: scale })) by {
        assert(hi.num * scale <= out.upper * hi.den) by(nonlinear_arith)
            requires hi.num <= out.upper * scale, hi.den == scale * scale;
    }
    transitive(Ratio { num: out.lower, den: scale }, lo, product(x, y));
    transitive(product(x, y), hi, Ratio { num: out.upper, den: scale });
}

pub open spec fn exact_power(x: Ratio, exponent: nat) -> Ratio {
    Ratio { num: budget::power(x.num, exponent), den: budget::power(x.den, exponent) }
}

proof fn square_power(base: nat, half: nat)
    ensures budget::power(base, 2 * half) == budget::power(base * base, half),
    decreases half,
{
    if half > 0 {
        let prior = (half - 1) as nat;
        square_power(base, prior);
        let small_power = budget::power(base, 2 * prior);
        assert(budget::power(base, 2 * prior + 1) == base * small_power);
        assert(budget::power(base, 2 * half) == base * (base * small_power));
        assert(budget::power(base * base, half) == (base * base) * small_power);
        assert(base * (base * small_power) == (base * base) * small_power) by(nonlinear_arith);
    }
}

// Two simultaneous instances of plan.fixed_power. Low and high have
// separate integer accumulators and the same sequence of exponent bits.
pub open spec fn power_loop(acc: Interval, base: Interval, exponent: nat, scale: nat) -> Interval
    decreases exponent,
{
    if exponent == 0 {
        acc
    } else {
        let next = if exponent % 2 == 1 { multiply(acc, base, scale) } else { acc };
        let half = exponent / 2;
        if half == 0 { next } else { power_loop(next, multiply(base, base, scale), half, scale) }
    }
}

pub proof fn power_loop_encloses(acc: Interval, base: Interval, exponent: nat, scale: nat,
    exact_acc: Ratio, exact_base: Ratio,
)
    requires scale > 0, contains(acc, scale, exact_acc), contains(base, scale, exact_base),
    ensures contains(power_loop(acc, base, exponent, scale), scale,
        product(exact_acc, exact_power(exact_base, exponent))),
    decreases exponent,
{
    if exponent == 0 {
        let x = product(exact_acc, exact_power(exact_base, exponent));
        assert(x.num == exact_acc.num && x.den == exact_acc.den) by(nonlinear_arith)
            requires x.num == exact_acc.num * 1nat, x.den == exact_acc.den * 1nat;
    } else {
        let half = exponent / 2;
        let odd = exponent % 2 == 1;
        lemma_fundamental_div_mod(exponent as int, 2);
        lemma_mod_bound(exponent as int, 2);
        assert(if odd { exponent == 2 * half + 1 } else { exponent == 2 * half });
        let next = if odd { multiply(acc, base, scale) } else { acc };
        let exact_next = if odd { product(exact_acc, exact_base) } else { exact_acc };
        if odd {
            multiply_encloses(acc, base, scale, exact_acc, exact_base);
        }
        let squared = product(exact_base, exact_base);
        square_power(exact_base.num, half);
        square_power(exact_base.den, half);
        let squared_power = exact_power(squared, half);
        let a = product(exact_next, squared_power);
        let b = product(exact_acc, exact_power(exact_base, exponent));
        if odd {
            assert(budget::power(exact_base.num, exponent) == exact_base.num * squared_power.num);
            assert(budget::power(exact_base.den, exponent) == exact_base.den * squared_power.den);
            assert(a.num == b.num && a.den == b.den) by(nonlinear_arith)
                requires a.num == (exact_acc.num * exact_base.num) * squared_power.num,
                    a.den == (exact_acc.den * exact_base.den) * squared_power.den,
                    b.num == exact_acc.num * (exact_base.num * squared_power.num),
                    b.den == exact_acc.den * (exact_base.den * squared_power.den);
        } else {
            assert(a == b);
        }
        if half > 0 {
            multiply_encloses(base, base, scale, exact_base, exact_base);
            power_loop_encloses(next, multiply(base, base, scale), half, scale, exact_next, squared);
        } else {
            assert(squared_power.num == 1 && squared_power.den == 1);
            assert(a.num == exact_next.num && a.den == exact_next.den) by(nonlinear_arith)
                requires a.num == exact_next.num * 1nat, a.den == exact_next.den * 1nat;
        }
    }
}

pub open spec fn fixed_power(base: Interval, exponent: nat, scale: nat) -> Interval {
    power_loop(Interval { lower: scale, upper: scale }, base, exponent, scale)
}

pub proof fn fixed_power_encloses(base: Interval, exponent: nat, scale: nat, exact: Ratio)
    requires scale > 0, contains(base, scale, exact),
    ensures contains(fixed_power(base, exponent, scale), scale, exact_power(exact, exponent)),
{
    let one = Ratio { num: 1, den: 1 };
    let p = exact_power(exact, exponent);
    let x = product(one, p);
    power_loop_encloses(Interval { lower: scale, upper: scale }, base, exponent, scale, one, exact);
    assert(x.num == p.num && x.den == p.den) by(nonlinear_arith)
        requires x.num == 1nat * p.num, x.den == 1nat * p.den;
}

pub open spec fn factor(population: nat, removed: nat, i: nat) -> Ratio {
    Ratio { num: (population - removed - i) as nat, den: (population - i) as nat }
}

proof fn factors_decrease(population: nat, removed: nat, first: nat, later: nat)
    requires first <= later, later + removed < population,
    ensures le(factor(population, removed, later), factor(population, removed, first)),
{
    let a = factor(population, removed, first);
    let b = factor(population, removed, later);
    assert(b.num * a.den <= a.num * b.den) by(nonlinear_arith)
        requires a.num == a.den - removed, b.num == b.den - removed, b.den <= a.den;
}

pub open spec fn exact_block(population: nat, removed: nat, start: nat, size: nat) -> Ratio {
    Ratio {
        num: budget::falling((population - removed - start) as nat, size),
        den: budget::falling((population - start) as nat, size),
    }
}

proof fn block_power_bounds(population: nat, removed: nat, start: nat, size: nat, lo: Ratio, hi: Ratio)
    requires start + size + removed <= population,
        forall|i: nat| start <= i < start + size ==> le(lo, #[trigger] factor(population, removed, i))
            && le(factor(population, removed, i), hi),
    ensures le(exact_power(lo, size), exact_block(population, removed, start, size)),
        le(exact_block(population, removed, start, size), exact_power(hi, size)),
    decreases size,
{
    if size > 0 {
        let prev = (size - 1) as nat;
        let before = exact_block(population, removed, start, prev);
        let last = factor(population, removed, start + prev);
        block_power_bounds(population, removed, start, prev, lo, hi);
        product_order(exact_power(lo, prev), lo, before, last);
        product_order(before, last, exact_power(hi, prev), hi);
        let block = exact_block(population, removed, start, size);
        assert(block == product(before, last));
        let a = product(exact_power(lo, prev), lo);
        let b = product(exact_power(hi, prev), hi);
        let x = exact_power(lo, size);
        let y = exact_power(hi, size);
        assert(a.num == x.num && a.den == x.den && b.num == y.num && b.den == y.den) by(nonlinear_arith)
            requires a.num == budget::power(lo.num, prev) * lo.num, x.num == lo.num * budget::power(lo.num, prev),
                a.den == budget::power(lo.den, prev) * lo.den, x.den == lo.den * budget::power(lo.den, prev),
                b.num == budget::power(hi.num, prev) * hi.num, y.num == hi.num * budget::power(hi.num, prev),
                b.den == budget::power(hi.den, prev) * hi.den, y.den == hi.den * budget::power(hi.den, prev);
    }
}

pub open spec fn block_bounds(population: nat, removed: nat, start: nat, size: nat, scale: nat) -> Interval {
    let first = factor(population, removed, start);
    let last = factor(population, removed, (start + size - 1) as nat);
    fixed_power(Interval {
        lower: rounded(last.num * scale, last.den).lower,
        upper: rounded(first.num * scale, first.den).upper,
    }, size, scale)
}

pub proof fn endpoints_enclose_block(population: nat, removed: nat, start: nat, size: nat, scale: nat)
    requires size > 0, scale > 0, start + size + removed <= population,
    ensures contains(block_bounds(population, removed, start, size, scale), scale,
        exact_block(population, removed, start, size)),
{
    let first = factor(population, removed, start);
    let last_index = (start + size - 1) as nat;
    let last = factor(population, removed, last_index);
    let l = rounded(last.num * scale, last.den);
    let h = rounded(first.num * scale, first.den);
    round_outward(last.num * scale, last.den);
    round_outward(first.num * scale, first.den);
    assert forall|i: nat| start <= i < start + size implies
        le(last, #[trigger] factor(population, removed, i)) && le(factor(population, removed, i), first) by {
        factors_decrease(population, removed, i, last_index);
        factors_decrease(population, removed, start, i);
    }
    block_power_bounds(population, removed, start, size, last, first);
    factors_decrease(population, removed, start, last_index);
    let base = Interval { lower: l.lower, upper: h.upper };
    transitive(last, first, Ratio { num: h.upper, den: scale });
    transitive(Ratio { num: l.lower, den: scale }, last, first);
    fixed_power_encloses(base, size, scale, last);
    fixed_power_encloses(base, size, scale, first);
    let lower_product = exact_power(last, size);
    let upper_product = exact_power(first, size);
    power_positive(last.den, size);
    power_positive(first.den, size);
    let bounds = block_bounds(population, removed, start, size, scale);
    let exact = exact_block(population, removed, start, size);
    transitive(Ratio { num: bounds.lower, den: scale }, lower_product, exact);
    transitive(exact, upper_product, Ratio { num: bounds.upper, den: scale });
}

proof fn power_positive(base: nat, exponent: nat)
    requires base > 0,
    ensures budget::power(base, exponent) > 0,
    decreases exponent,
{
    if exponent > 0 {
        let prev = (exponent - 1) as nat;
        power_positive(base, prev);
        assert(base * budget::power(base, prev) > 0) by(nonlinear_arith)
            requires base > 0, budget::power(base, prev) > 0;
    }
}

pub open spec fn edge(factors: nat, segments: nat, j: nat) -> nat {
    j * factors / segments
}

proof fn edge_step(factors: nat, segments: nat, j: nat)
    requires 0 < segments <= factors,
    ensures edge(factors, segments, j) < edge(factors, segments, j + 1),
{
    let q = edge(factors, segments, j) as int;
    let d = segments as int;
    let f = factors as int;
    let x = j as int * f;
    let y = (j as int + 1) * f;
    lemma_fundamental_div_mod(x, d);
    lemma_mod_bound(x, d);
    let r = x % d;
    assert(y == x + f) by(nonlinear_arith)
        requires x == j as int * f, y == (j as int + 1) * f;
    assert((q + 1) * d <= y) by(nonlinear_arith)
        requires x == d * q + r, r >= 0, y == x + f, d <= f;
    lemma_div_is_ordered((q + 1) * d, y, d);
    lemma_div_by_multiple(q + 1, d);
}

proof fn edge_limit(factors: nat, segments: nat, j: nat)
    requires 0 < segments, j <= segments,
    ensures edge(factors, segments, j) <= factors,
        j == segments ==> edge(factors, segments, j) == factors,
        j == 0 ==> edge(factors, segments, j) == 0,
{
    lemma_div_by_multiple(factors as int, segments as int);
    assert(j * factors <= factors * segments) by(nonlinear_arith) requires j <= segments;
    lemma_div_is_ordered((j * factors) as int, (factors * segments) as int, segments as int);
    if j == 0 {
        lemma_div_by_multiple(0, segments as int);
    }
    if j == segments {
        assert(j * factors == factors * segments) by(nonlinear_arith) requires j == segments;
    }
}

proof fn exact_split(units: nat, prefix: nat, extra: nat)
    requires prefix + extra <= units,
    ensures budget::falling(units, prefix + extra) ==
        budget::falling(units, prefix) * budget::falling((units - prefix) as nat, extra),
    decreases extra,
{
    let start = (units - prefix) as nat;
    let first = budget::falling(units, prefix);
    if extra == 0 {
        assert(budget::falling(start, extra) == 1);
        assert(first * 1nat == first) by(nonlinear_arith);
    } else {
        let prev = (extra - 1) as nat;
        exact_split(units, prefix, prev);
        let rest = budget::falling(start, prev);
        let factor = budget::remaining(start, prev);
        assert(budget::remaining(units, prefix + prev) == factor);
        assert(budget::falling(units, prefix + extra) == (first * rest) * factor);
        assert(budget::falling(start, extra) == rest * factor);
        assert((first * rest) * factor == first * (rest * factor)) by(nonlinear_arith);
    }
}

// Same prefix order and integer segment endpoints as plan.all_pass_bounds.
pub open spec fn segmented(population: nat, removed: nat, factors: nat, segments: nat, steps: nat, scale: nat)
    -> Interval
    decreases steps,
{
    if steps == 0 {
        Interval { lower: scale, upper: scale }
    } else {
        let prev = (steps - 1) as nat;
        let start = edge(factors, segments, prev);
        let end = edge(factors, segments, steps);
        multiply(segmented(population, removed, factors, segments, prev, scale),
            block_bounds(population, removed, start, (end - start) as nat, scale), scale)
    }
}

pub proof fn segmented_encloses(population: nat, removed: nat, factors: nat, segments: nat, steps: nat, scale: nat)
    requires 0 < scale, 0 < segments <= factors, steps <= segments, removed + factors <= population,
    ensures contains(segmented(population, removed, factors, segments, steps, scale), scale,
        exact_block(population, removed, 0, edge(factors, segments, steps))),
    decreases steps,
{
    let end = edge(factors, segments, steps);
    edge_limit(factors, segments, steps);
    if steps == 0 {
        assert(end == 0);
        let x = exact_block(population, removed, 0, end);
        assert(x.num == 1 && x.den == 1);
        assert(contains(Interval { lower: scale, upper: scale }, scale, x)) by {
            assert(scale * 1nat == 1nat * scale) by(nonlinear_arith);
        }
    } else {
        let prev = (steps - 1) as nat;
        let start = edge(factors, segments, prev);
        edge_step(factors, segments, prev);
        let size = (end - start) as nat;
        segmented_encloses(population, removed, factors, segments, prev, scale);
        endpoints_enclose_block(population, removed, start, size, scale);
        let a = exact_block(population, removed, 0, start);
        let b = exact_block(population, removed, start, size);
        exact_split((population - removed) as nat, start, size);
        exact_split(population, start, size);
        assert(product(a, b) == exact_block(population, removed, 0, end));
        let prefix = segmented(population, removed, factors, segments, prev, scale);
        let extra = block_bounds(population, removed, start, size, scale);
        multiply_encloses(prefix, extra, scale, a, b);
        assert(segmented(population, removed, factors, segments, steps, scale)
            == multiply(prefix, extra, scale));
    }
}

pub proof fn planner_brackets(population: nat, removed: nat, factors: nat, segments: nat, scale: nat)
    requires 0 < scale, 0 < segments <= factors, removed + factors <= population,
    ensures contains(segmented(population, removed, factors, segments, segments, scale), scale,
        exact_block(population, removed, 0, factors)),
        exact_block(population, removed, 0, factors).den > 0,
{
    edge_limit(factors, segments, segments);
    segmented_encloses(population, removed, factors, segments, segments, scale);
    budget::falling_positive(population, factors);
}

// An inconclusive bracket requires the exact fallback. Equality can pass
// only via the upper comparison or the exact ratio.
pub proof fn risk_decision(bounds: Interval, scale: nat, exact: Ratio, risk: Ratio)
    requires scale > 0, exact.den > 0, risk.den > 0, contains(bounds, scale, exact),
    ensures bounds.upper * risk.den <= risk.num * scale ==> le(exact, risk),
        bounds.lower * risk.den > risk.num * scale ==> !le(exact, risk),
{
    if bounds.upper * risk.den <= risk.num * scale {
        transitive(exact, Ratio { num: bounds.upper, den: scale }, risk);
    }
    if bounds.lower * risk.den > risk.num * scale && le(exact, risk) {
        transitive(Ratio { num: bounds.lower, den: scale }, exact, risk);
    }
}

// Whichever count is smaller can be the number of factors.
pub proof fn shorter_product(population: nat, bad: nat, draws: nat)
    requires draws + bad <= population,
    ensures ({
        let direct = exact_block(population, bad, 0, draws);
        let complement = exact_block(population, draws, 0, bad);
        &&& direct.den > 0 && complement.den > 0
        &&& direct.num * complement.den == complement.num * direct.den
    }),
{
    residual::complement_representation(population, bad, draws);
}

pub proof fn planner_risk_decision(population: nat, bad: nat, draws: nat, segments: nat, scale: nat, risk: Ratio)
    requires 0 < scale, risk.den > 0, 0 < segments <= bad, segments <= draws, draws + bad <= population,
    ensures ({
        let factors = if bad < draws { bad } else { draws };
        let removed = if bad < draws { draws } else { bad };
        let bounds = segmented(population, removed, factors, segments, segments, scale);
        let actual = exact_block(population, bad, 0, draws);
        &&& contains(bounds, scale, actual)
        &&& bounds.upper * risk.den <= risk.num * scale ==> le(actual, risk)
        &&& bounds.lower * risk.den > risk.num * scale ==> !le(actual, risk)
    }),
{
    let (factors, removed) = if bad < draws { (bad, draws) } else { (draws, bad) };
    let bounds = segmented(population, removed, factors, segments, segments, scale);
    let exact = exact_block(population, removed, 0, factors);
    let actual = exact_block(population, bad, 0, draws);
    planner_brackets(population, removed, factors, segments, scale);
    shorter_product(population, bad, draws);
    if bad < draws {
        assert(le(actual, exact) && le(exact, actual));
        transitive(Ratio { num: bounds.lower, den: scale }, exact, actual);
        transitive(actual, exact, Ratio { num: bounds.upper, den: scale });
    }
    risk_decision(bounds, scale, actual, risk);
}

}
