//! Residual zero-miss sampling after a sound deterministic census.
use crate::budget;
use vstd::prelude::*;

verus! {

pub enum Status {
    KnownPassing,
    KnownFailing,
    Residual,
}

pub struct Unit {
    pub status: Status,
    pub actual_failure: bool,
}

pub struct Census {
    pub passing: nat,
    pub failing: nat,
    pub residual: nat,
    pub residual_failing: nat,
    pub actual_failing: nat,
}

pub open spec fn census(units: Seq<Unit>) -> Census
    decreases units.len(),
{
    if units.len() == 0 {
        Census { passing: 0, failing: 0, residual: 0, residual_failing: 0, actual_failing: 0 }
    } else {
        let last = units.last();
        let prev = census(units.drop_last());
        Census {
            passing: prev.passing + if last.status is KnownPassing { 1nat } else { 0 },
            failing: prev.failing + if last.status is KnownFailing { 1nat } else { 0 },
            residual: prev.residual + if last.status is Residual { 1nat } else { 0 },
            residual_failing: prev.residual_failing
                + if last.status is Residual && last.actual_failure { 1nat } else { 0 },
            actual_failing: prev.actual_failing + if last.actual_failure { 1nat } else { 0 },
        }
    }
}

pub open spec fn sound_labels(units: Seq<Unit>) -> bool {
    forall|i: int| 0 <= i < units.len() ==> {
        let unit = #[trigger] units[i];
        &&& unit.status is KnownPassing ==> !unit.actual_failure
        &&& unit.status is KnownFailing ==> unit.actual_failure
    }
}

pub proof fn sound_census(units: Seq<Unit>)
    requires sound_labels(units),
    ensures ({
        let c = census(units);
        &&& c.passing + c.failing + c.residual == units.len()
        &&& c.residual_failing <= c.residual
        &&& c.actual_failing == c.failing + c.residual_failing
    }),
    decreases units.len(),
{
    if units.len() > 0 {
        let prev = units.drop_last();
        assert forall|i: int| 0 <= i < prev.len() implies {
            let unit = #[trigger] prev[i];
            &&& unit.status is KnownPassing ==> !unit.actual_failure
            &&& unit.status is KnownFailing ==> unit.actual_failure
        } by { assert(prev[i] == units[i]); }
        sound_census(prev);
        let unit = units.last();
        assert(unit == units[units.len() - 1]);
        match unit.status {
            Status::KnownPassing => (),
            Status::KnownFailing => (),
            Status::Residual => (),
        }
    }
}

pub enum Route {
    Reject,
    ExactFit,
    Sample,
}

pub open spec fn route(known_failing: nat, residual: nat, budget: nat) -> Route {
    if known_failing > budget {
        Route::Reject
    } else if known_failing + residual <= budget {
        Route::ExactFit
    } else {
        Route::Sample
    }
}

pub open spec fn threshold(known_failing: nat, budget: nat) -> nat {
    if known_failing <= budget { (budget + 1 - known_failing) as nat } else { 0 }
}

pub proof fn classify(c: Census, population: nat, budget: nat)
    requires c.passing + c.failing + c.residual == population,
        c.residual_failing <= c.residual, c.actual_failing == c.failing + c.residual_failing,
    ensures c.residual == (population - c.passing - c.failing) as nat,
        route(c.failing, c.residual, budget) is Reject ==> c.actual_failing > budget,
        route(c.failing, c.residual, budget) is ExactFit ==> c.actual_failing <= budget,
        route(c.failing, c.residual, budget) is Sample ==> ({
            let h = threshold(c.failing, budget);
            &&& 1 <= h <= c.residual
            &&& (c.actual_failing > budget <==> c.residual_failing >= h)
            &&& c.actual_failing > budget ==>
                (c.residual - c.residual_failing) as nat <= (c.residual - h) as nat
        }),
{}

pub open spec fn passing_in(c: Census) -> nat {
    if c.residual_failing <= c.residual { (c.residual - c.residual_failing) as nat } else { 0 }
}

pub open spec fn sample_cap(c: Census, budget: nat) -> nat {
    budget::remaining(c.residual, threshold(c.failing, budget))
}

pub open spec fn all_pass_prefixes(pass: spec_fn(nat) -> nat, k: nat, residual: nat, draws: nat) -> bool {
    forall|i: nat| i < draws ==> #[trigger] pass(i + 1) * budget::remaining(residual, i)
        <= pass(i) * budget::remaining(k, i)
}

pub proof fn sampled_false_approval(units: Seq<Unit>, budget: nat, draws: nat,
    pass: spec_fn(nat) -> nat, accepted: nat,
)
    requires sound_labels(units),
        route(census(units).failing, census(units).residual, budget) is Sample,
        census(units).actual_failing > budget,
        draws <= census(units).residual, pass(0) > 0, accepted <= pass(draws),
        all_pass_prefixes(pass, passing_in(census(units)), census(units).residual, draws),
    ensures budget::falling(census(units).residual, draws) > 0,
        accepted * budget::falling(census(units).residual, draws)
            <= pass(0) * budget::falling(sample_cap(census(units), budget), draws),
{
    let c = census(units);
    sound_census(units);
    classify(c, units.len(), budget);
    let k = passing_in(c);
    let cap = sample_cap(c, budget);
    assert(k <= cap <= c.residual);
    budget::finite_population_false_approval(pass, k, c.residual, draws, accepted);
    budget::falling_monotone(k, cap, draws);
    assert(pass(0) * budget::falling(k, draws) <= pass(0) * budget::falling(cap, draws))
        by(nonlinear_arith) requires budget::falling(k, draws) <= budget::falling(cap, draws);
}

pub proof fn falling_zero(units: nat, draws: nat)
    requires units < draws,
    ensures budget::falling(units, draws) == 0,
    decreases draws,
{
    let prev = (draws - 1) as nat;
    if units < prev {
        falling_zero(units, prev);
    } else {
        assert(units == prev);
        assert(budget::remaining(units, prev) == 0);
    }
    let left = budget::falling(units, prev);
    let right = budget::remaining(units, prev);
    assert(budget::falling(units, draws) == left * right);
    assert(left * right == 0) by(nonlinear_arith) requires left == 0 || right == 0;
}

pub proof fn edge_cases(c: Census, population: nat, budget: nat, draws: nat)
    requires c.passing + c.failing + c.residual == population,
        c.residual_failing <= c.residual, c.actual_failing == c.failing + c.residual_failing,
    ensures c.residual == 0 ==> !(route(c.failing, c.residual, budget) is Sample),
        route(c.failing, c.residual, budget) is Sample ==> ({
            let cap = sample_cap(c, budget);
            &&& draws == 0 ==> budget::falling(cap, draws) == 1
                && budget::falling(c.residual, draws) == 1
            &&& cap < draws <= c.residual ==> budget::falling(cap, draws) == 0
                && budget::falling(c.residual, draws) > 0
            &&& draws == c.residual ==> budget::falling(cap, draws) == 0
                && budget::falling(c.residual, draws) > 0
        }),
{
    if route(c.failing, c.residual, budget) is Sample {
        classify(c, population, budget);
        let cap = sample_cap(c, budget);
        assert(cap < c.residual);
        if cap < draws <= c.residual {
            falling_zero(cap, draws);
            budget::falling_positive(c.residual, draws);
        }
    }
}

pub proof fn normalized_nonincreasing(passing: nat, population: nat, earlier: nat, later: nat)
    requires passing <= population, earlier <= later <= population,
    ensures budget::falling(passing, later) * budget::falling(population, earlier)
        <= budget::falling(passing, earlier) * budget::falling(population, later),
    decreases later - earlier,
{
    if earlier < later {
        let prev = (later - 1) as nat;
        normalized_nonincreasing(passing, population, earlier, prev);
        let earlier_good = budget::falling(passing, earlier);
        let earlier_all = budget::falling(population, earlier);
        let prev_good = budget::falling(passing, prev);
        let prev_all = budget::falling(population, prev);
        let good = budget::remaining(passing, prev);
        let all = budget::remaining(population, prev);
        assert((prev_good * good) * earlier_all <= earlier_good * (prev_all * all))
            by(nonlinear_arith) requires prev_good * earlier_all <= earlier_good * prev_all, good <= all;
        assert(budget::falling(passing, later) == prev_good * good);
        assert(budget::falling(population, later) == prev_all * all);
    }
}

pub open spec fn meets_risk(passing: nat, population: nat, draws: nat, a: nat, b: nat) -> bool {
    b * budget::falling(passing, draws) <= a * budget::falling(population, draws)
}

pub proof fn minimum_sample(passing: nat, population: nat, draws: nat, a: nat, b: nat)
    requires passing <= population, draws <= population, 0 < b, a <= b,
        meets_risk(passing, population, draws, a, b),
        draws > 0 ==> !meets_risk(passing, population, (draws - 1) as nat, a, b),
    ensures budget::falling(population, draws) > 0,
        draws == 0 ==> a == b,
        forall|i: nat| i < draws ==> !#[trigger] meets_risk(passing, population, i, a, b),
{
    budget::falling_positive(population, draws);
    if draws > 0 {
        let prev = (draws - 1) as nat;
        budget::falling_positive(population, prev);
        assert forall|i: nat| i < draws implies !#[trigger] meets_risk(passing, population, i, a, b) by {
            normalized_nonincreasing(passing, population, i, prev);
            let pi = budget::falling(passing, i);
            let ti = budget::falling(population, i);
            let pp = budget::falling(passing, prev);
            let tp = budget::falling(population, prev);
            if meets_risk(passing, population, i, a, b) {
                budget::falling_positive(population, i);
                assert(b * pp <= a * tp) by(nonlinear_arith)
                    requires pp * ti <= pi * tp, b * pi <= a * ti, ti > 0;
            }
        }
    } else {
        assert(budget::falling(passing, draws) == 1);
        assert(budget::falling(population, draws) == 1);
        assert(b * 1nat <= a * 1nat);
        assert(b <= a) by(nonlinear_arith) requires b * 1nat <= a * 1nat;
    }
}

proof fn falling_split(population: nat, first: nat, next: nat)
    requires first + next <= population,
    ensures budget::falling(population, first + next)
        == budget::falling(population, first) * budget::falling((population - first) as nat, next),
    decreases next,
{
    if next > 0 {
        let prev = (next - 1) as nat;
        let remaining = (population - first) as nat;
        falling_split(population, first, prev);
        assert(budget::remaining(population, first + prev) == budget::remaining(remaining, prev));
        let left = budget::falling(population, first);
        let right = budget::falling(remaining, prev);
        let rest = budget::remaining(remaining, prev);
        assert(budget::falling(population, first + next) == (left * right) * rest);
        assert(budget::falling(remaining, next) == right * rest);
        assert((left * right) * rest == left * (right * rest)) by(nonlinear_arith);
    } else {
        let remaining = (population - first) as nat;
        assert(budget::falling(remaining, next) == 1);
        let left = budget::falling(population, first);
        assert(left * 1 == left) by(nonlinear_arith);
    }
}

pub proof fn complement_representation(population: nat, bad: nat, draws: nat)
    requires bad <= population, draws <= population,
    ensures budget::falling(population, draws) > 0, budget::falling(population, bad) > 0,
        budget::falling((population - bad) as nat, draws) * budget::falling(population, bad)
            == budget::falling((population - draws) as nat, bad) * budget::falling(population, draws),
{
    budget::falling_positive(population, draws);
    budget::falling_positive(population, bad);
    if draws + bad <= population {
        falling_split(population, bad, draws);
        falling_split(population, draws, bad);
        let a = budget::falling((population - bad) as nat, draws);
        let b = budget::falling(population, bad);
        let c = budget::falling((population - draws) as nat, bad);
        let d = budget::falling(population, draws);
        assert(a * b == c * d) by(nonlinear_arith) requires b * a == d * c;
    } else {
        falling_zero((population - bad) as nat, draws);
        falling_zero((population - draws) as nat, bad);
        assert(budget::falling((population - bad) as nat, draws) == 0);
        assert(budget::falling((population - draws) as nat, bad) == 0);
        assert(0nat * budget::falling(population, bad) == 0nat * budget::falling(population, draws))
            by(nonlinear_arith);
    }
}

pub open spec fn binomial(population: nat, draws: nat) -> nat
    decreases population,
{
    if draws == 0 {
        1
    } else if draws > population {
        0
    } else {
        let prior = (population - 1) as nat;
        binomial(prior, draws) + binomial(prior, (draws - 1) as nat)
    }
}

proof fn leading_factor(population: nat, draws: nat)
    requires 0 < draws <= population,
    ensures budget::falling(population, draws) == population
        * budget::falling((population - 1) as nat, (draws - 1) as nat),
{
    let prev = (draws - 1) as nat;
    falling_split(population, 1, prev);
    assert(budget::falling(population, 1) == budget::falling(population, 0) * budget::remaining(population, 0));
    assert(budget::falling(population, 1) == population) by(nonlinear_arith)
        requires budget::falling(population, 1) == 1nat * population;
}

pub proof fn binomial_scaling(population: nat, draws: nat)
    ensures binomial(population, draws) * budget::falling(draws, draws) == budget::falling(population, draws),
    decreases population,
{
    if draws == 0 {
        assert(budget::falling(draws, draws) == 1 && budget::falling(population, draws) == 1);
        assert(1nat * 1nat == 1) by(nonlinear_arith);
    } else if draws > population {
        falling_zero(population, draws);
        assert(0nat * budget::falling(draws, draws) == 0) by(nonlinear_arith);
    } else {
        let p = (population - 1) as nat;
        let d = (draws - 1) as nat;
        binomial_scaling(p, draws);
        binomial_scaling(p, d);
        leading_factor(population, draws);
        leading_factor(draws, draws);
        let x = binomial(p, draws);
        let y = binomial(p, d);
        let fac = budget::falling(draws, draws);
        let prev = budget::falling(d, d);
        let keep = budget::falling(p, d);
        let rest = budget::remaining(p, d);
        assert(budget::falling(p, draws) == keep * rest);
        assert(rest + draws == population);
        assert((x + y) * fac == population * keep) by(nonlinear_arith)
            requires x * fac == keep * rest, y * prev == keep, fac == draws * prev, rest + draws == population;
        assert(binomial(population, draws) == x + y);
    }
}

pub proof fn binomial_ratio(passing: nat, population: nat, draws: nat)
    requires passing <= population, draws <= population,
    ensures binomial(population, draws) > 0,
        binomial(passing, draws) * budget::falling(population, draws)
            == budget::falling(passing, draws) * binomial(population, draws),
{
    binomial_scaling(passing, draws);
    binomial_scaling(population, draws);
    budget::falling_positive(population, draws);
    let fac = budget::falling(draws, draws);
    let a = binomial(passing, draws);
    let b = binomial(population, draws);
    let c = budget::falling(passing, draws);
    let d = budget::falling(population, draws);
    assert(b > 0 && a * d == c * b) by(nonlinear_arith)
        requires a * fac == c, b * fac == d, d > 0;
}

pub proof fn binomial_complement(population: nat, bad: nat, draws: nat)
    requires bad <= population, draws <= population,
    ensures binomial(population, draws) > 0, binomial(population, bad) > 0,
        binomial((population - bad) as nat, draws) * binomial(population, bad)
            == binomial((population - draws) as nat, bad) * binomial(population, draws),
{
    let good = (population - bad) as nat;
    let unsampled = (population - draws) as nat;
    binomial_ratio(good, population, draws);
    binomial_ratio(unsampled, population, bad);
    complement_representation(population, bad, draws);
    let a = binomial(good, draws);
    let b = binomial(population, draws);
    let c = binomial(unsampled, bad);
    let d = binomial(population, bad);
    let e = budget::falling(good, draws);
    let f = budget::falling(population, draws);
    let g = budget::falling(unsampled, bad);
    let h = budget::falling(population, bad);
    assert(a * d == c * b) by(nonlinear_arith)
        requires a * f == e * b, c * h == g * d, e * h == g * f, f > 0, h > 0;
}

}
