use vstd::prelude::*;
verus! {

pub open spec fn power(base: nat, n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { base * power(base, (n-1) as nat) }
}

// A draw has total original weight m. At most k tickets pass the
// conservative charge classifier for the over-budget stratum.
pub proof fn repeated(k: nat, m: nat, a: nat, b: nat, n: nat)
    requires k*b <= m*a,
    ensures power(k,n)*power(b,n) <= power(m,n)*power(a,n),
    decreases n,
{
    if n > 0 {
        let prev = (n-1) as nat;
        repeated(k,m,a,b,prev);
        let l = power(k,prev)*power(b,prev);
        let r = power(m,prev)*power(a,prev);
        assert((k*b)*l <= (m*a)*r) by(nonlinear_arith)
            requires k*b <= m*a, l <= r;
        assert(power(k,n)*power(b,n) == (k*b)*l) by(nonlinear_arith)
            requires power(k,n)==k*power(k,prev), power(b,n)==b*power(b,prev),
                     l==power(k,prev)*power(b,prev);
        assert(power(m,n)*power(a,n) == (m*a)*r) by(nonlinear_arith)
            requires power(m,n)==m*power(m,prev), power(a,n)==a*power(a,prev),
                     r==power(m,prev)*power(a,prev);
    }
}

// Projection of the joint sampling law has the original IID marginal.
// Of its copies of the passing subsequences, combined approval can use
// at most all of them, regardless of dependence across strata.
pub proof fn false_approval(k: nat, m: nat, a: nat, b: nat, n: nat,
    copies: nat, accepted: nat)
    requires m > 0, b > 0, copies > 0, k*b <= m*a,
             accepted <= copies*power(k,n),
    ensures accepted*power(b,n) <= (copies*power(m,n))*power(a,n),
{
    repeated(k,m,a,b,n);
    let x = power(k,n);
    let y = power(b,n);
    let z = power(m,n);
    let w = power(a,n);
    assert(accepted*y <= (copies*z)*w) by(nonlinear_arith)
        requires accepted <= copies*x, x*y <= z*w;
}

// Measure every surviving prefix event in the same finite campaign law.
// The test may use fresh dependent draws if its conditional miss bound
// holds after every previous pass in the over-budget stratum.
pub proof fn conditional_prefix(pass: spec_fn(nat) -> nat, a: nat, b: nat, n: nat)
    requires b > 0,
        forall|i:nat| i < n ==> #[trigger] pass(i+1)*b <= pass(i)*a,
    ensures pass(n)*power(b,n) <= pass(0)*power(a,n),
    decreases n,
{
    if n > 0 {
        let i = (n-1) as nat;
        conditional_prefix(pass,a,b,i);
        assert(i+1 == n);
        assert(pass(i+1)*b <= pass(i)*a);
        let x = power(b,i);
        let y = power(a,i);
        assert(pass(n)*(b*x) <= pass(0)*(a*y)) by(nonlinear_arith)
            requires pass(n)*b <= pass(i)*a, pass(i)*x <= pass(0)*y;
    }
}

// After s distinct passing units have been removed, the ratio of
// remaining passing units cannot exceed the original bound.
pub proof fn without_replacement(k:nat, m:nat, s:nat, a:nat, b:nat)
    requires s <= k <= m, s < m, 0 < b, a <= b, k*b <= m*a,
    ensures ((k-s) as nat)*b <= ((m-s) as nat)*a,
{
    assert(s*a <= s*b) by(nonlinear_arith) requires a <= b;
    assert(((k-s) as nat)*b == k*b - s*b) by(nonlinear_arith) requires s <= k;
    assert(((m-s) as nat)*a == m*a - s*a) by(nonlinear_arith) requires s <= m;
}

pub open spec fn remaining(units: nat, draws: nat) -> nat {
    if draws <= units { (units - draws) as nat } else { 0 }
}

pub open spec fn falling(units: nat, draws: nat) -> nat
    decreases draws,
{
    if draws == 0 { 1 } else {
        let previous = (draws - 1) as nat;
        falling(units,previous) * remaining(units,previous)
    }
}

pub proof fn falling_positive(units: nat, draws: nat)
    requires draws <= units,
    ensures falling(units,draws) > 0,
    decreases draws,
{
    if draws > 0 {
        let previous = (draws-1) as nat;
        falling_positive(units,previous);
        assert(falling(units,previous) * remaining(units,previous) > 0) by(nonlinear_arith)
            requires falling(units,previous) > 0, remaining(units,previous) > 0;
    }
}

pub proof fn falling_monotone(k: nat, m: nat, draws: nat)
    requires k <= m,
    ensures falling(k,draws) <= falling(m,draws),
    decreases draws,
{
    if draws > 0 {
        let previous = (draws-1) as nat;
        falling_monotone(k,m,previous);
        assert(falling(k,previous) * remaining(k,previous)
            <= falling(m,previous) * remaining(m,previous)) by(nonlinear_arith)
            requires falling(k,previous) <= falling(m,previous),
                remaining(k,previous) <= remaining(m,previous);
    }
}

// One finite law measures all-pass prefixes in the offending stratum.
// Uniform draws of distinct units give equality in the transition premise
// for its exact passing population, including prefixes with zero mass.
pub proof fn without_replacement_prefixes(pass: spec_fn(nat) -> nat,
    k: nat, m: nat, draws: nat,
)
    requires k <= m, draws <= m,
        forall|i:nat| i < draws ==> #[trigger] pass(i+1)*remaining(m,i) <= pass(i)*remaining(k,i),
    ensures pass(draws)*falling(m,draws) <= pass(0)*falling(k,draws),
        (forall|i:nat| i < draws ==> #[trigger] pass(i+1)*remaining(m,i) == pass(i)*remaining(k,i))
            ==> pass(draws)*falling(m,draws) == pass(0)*falling(k,draws),
    decreases draws,
{
    if draws > 0 {
        let previous = (draws-1) as nat;
        without_replacement_prefixes(pass,k,m,previous);
        assert(previous+1 == draws);
        let x = falling(m,previous);
        let y = falling(k,previous);
        let total = remaining(m,previous);
        let passing = remaining(k,previous);
        assert(pass(previous+1)*total <= pass(previous)*passing);
        assert(pass(draws)*(x*total) <= pass(0)*(y*passing)) by(nonlinear_arith)
            requires pass(draws)*total <= pass(previous)*passing, pass(previous)*x <= pass(0)*y;
        if forall|i:nat| i < draws ==> #[trigger] pass(i+1)*remaining(m,i) == pass(i)*remaining(k,i) {
            assert(pass(previous+1)*total == pass(previous)*passing);
            assert(pass(draws)*(x*total) == pass(0)*(y*passing)) by(nonlinear_arith)
                requires pass(draws)*total == pass(previous)*passing, pass(previous)*x == pass(0)*y;
        }
    }
}

// Whole-campaign approval requires this stratum's passes. Only its original
// sampling law is constrained. Other strata may be dependent with it.
pub proof fn finite_population_false_approval(pass: spec_fn(nat) -> nat,
    k: nat, m: nat, draws: nat, accepted: nat,
)
    requires k <= m, draws <= m, pass(0) > 0, accepted <= pass(draws),
        forall|i:nat| i < draws ==> #[trigger] pass(i+1)*remaining(m,i) <= pass(i)*remaining(k,i),
    ensures falling(m,draws) > 0,
        accepted*falling(m,draws) <= pass(0)*falling(k,draws),
{
    falling_positive(m,draws);
    without_replacement_prefixes(pass,k,m,draws);
    assert(accepted*falling(m,draws) <= pass(draws)*falling(m,draws)) by(nonlinear_arith)
        requires accepted <= pass(draws);
}

pub proof fn two_bad_closed_form(m: nat, draws: nat)
    requires 2 <= m, draws <= m,
    ensures falling((m-2) as nat,draws) * m * ((m-1) as nat)
        == falling(m,draws) * remaining(m,draws) * remaining(m,draws+1),
    decreases draws,
{
    if draws > 0 {
        let previous = (draws-1) as nat;
        let good = (m-2) as nat;
        two_bad_closed_form(m,previous);
        assert(remaining(good,previous) == remaining(m,draws+1));
        assert(remaining(m,previous+1) == remaining(m,draws));
        let a = falling(good,previous);
        let b = falling(m,previous);
        let c = (m-1) as nat;
        let x = remaining(m,previous);
        let y = remaining(m,draws);
        let z = remaining(m,draws+1);
        assert((a*z)*m*c == (b*x)*y*z) by(nonlinear_arith)
            requires a*m*c == b*x*y;
    }
}

pub proof fn strict_one_unit_budget(k: nat, m: nat)
    requires k <= m, m - k > 1,
    ensures 2 <= m, k <= (m-2) as nat,
{}

pub proof fn illustrative_minimum(draws: nat)
    requires draws <= 65536,
    ensures (100 * remaining(65536,draws) * remaining(65536,draws+1)
        <= 65536 * 65535) <==> draws >= 58982,
{
    if draws >= 58982 {
        assert(remaining(65536,draws) <= 6554 && remaining(65536,draws+1) <= 6553);
        assert(100 * remaining(65536,draws) * remaining(65536,draws+1) <= 65536 * 65535)
            by(nonlinear_arith)
            requires remaining(65536,draws) <= 6554, remaining(65536,draws+1) <= 6553;
    } else {
        assert(remaining(65536,draws) >= 6555 && remaining(65536,draws+1) >= 6554);
        assert(100 * remaining(65536,draws) * remaining(65536,draws+1) > 65536 * 65535)
            by(nonlinear_arith)
            requires remaining(65536,draws) >= 6555, remaining(65536,draws+1) >= 6554;
    }
}

pub proof fn exact_two_bad_minimum(draws: nat)
    requires draws <= 65536,
    ensures (100 * falling(65534,draws) <= falling(65536,draws)) <==> draws >= 58982,
{
    two_bad_closed_form(65536,draws);
    falling_positive(65536,draws);
    illustrative_minimum(draws);
    let good = falling(65534,draws);
    let total = falling(65536,draws);
    let denominator = 65536nat * 65535nat;
    let x = remaining(65536,draws);
    let y = remaining(65536,draws+1);
    let numerator = x * y;
    assert(good * denominator == total * numerator) by(nonlinear_arith)
        requires good * 65536 * 65535 == total * x * y,
            denominator == 65536 * 65535, numerator == x * y;
    assert(100 * numerator == 100 * x * y) by(nonlinear_arith) requires numerator == x * y;
    assert((100 * good <= total) <==> (100 * numerator <= denominator)) by(nonlinear_arith)
        requires good * denominator == total * numerator, total > 0, denominator > 0;
}

pub proof fn illustrative_false_approval(pass: spec_fn(nat) -> nat,
    k: nat, draws: nat, accepted: nat,
)
    requires k <= 65536, 65536 - k > 1, 58982 <= draws <= 65536,
        pass(0) > 0, accepted <= pass(draws),
        forall|i:nat| i < draws ==> #[trigger] pass(i+1)*remaining(65536,i) <= pass(i)*remaining(k,i),
    ensures 100 * accepted <= pass(0),
{
    strict_one_unit_budget(k,65536);
    finite_population_false_approval(pass,k,65536,draws,accepted);
    falling_monotone(k,65534,draws);
    exact_two_bad_minimum(draws);
    let total = falling(65536,draws);
    let good = falling(k,draws);
    assert(100 * accepted <= pass(0)) by(nonlinear_arith)
        requires accepted * total <= pass(0) * good,
            100 * good <= total, total > 0;
}

}
