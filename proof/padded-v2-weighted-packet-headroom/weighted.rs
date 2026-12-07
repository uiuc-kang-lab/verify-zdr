//! Exact one-tape inversion for the original weighted clipped bound.
use crate::headroom as local;
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

pub type Tapes<K> = Seq<(K, nat)>;
pub type FixedCaps<K> = spec_fn(K) -> int;

pub open spec fn mass<K>(rows: Tapes<K>) -> int
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else { rows.last().1 as int + mass(rows.drop_last()) }
}

pub open spec fn selected_mass<K>(rows: Tapes<K>, selected: K) -> int
    decreases rows.len(),
{
    if rows.len() == 0 {
        0
    } else {
        let (key, weight) = rows.last();
        (if key == selected { weight as int } else { 0 })
            + selected_mass(rows.drop_last(), selected)
    }
}

pub open spec fn other_weighted<K>(rows: Tapes<K>, selected: K, fixed: FixedCaps<K>) -> int
    decreases rows.len(),
{
    if rows.len() == 0 {
        0
    } else {
        let (key, weight) = rows.last();
        (if key == selected { 0 } else { weight as int * fixed(key) })
            + other_weighted(rows.drop_last(), selected, fixed)
    }
}

// Every occurrence supplies its original weight. Each cap has denominator
// population * denominator, after lifting the fixed caps to that denominator.
pub open spec fn original_numerator<K>(
    rows: Tapes<K>, selected: K, fixed: FixedCaps<K>, b: local::Budget, bad: int,
) -> int
    decreases rows.len(),
{
    if rows.len() == 0 {
        0
    } else {
        let (key, weight) = rows.last();
        weight as int * (if key == selected {
            local::scaled_cap(b, bad)
        } else {
            b.population * fixed(key)
        }) + original_numerator(rows.drop_last(), selected, fixed, b, bad)
    }
}

pub open spec fn original_fits<K>(
    rows: Tapes<K>, selected: K, fixed: FixedCaps<K>, b: local::Budget, bad: int,
) -> bool {
    original_numerator(rows, selected, fixed, b, bad) <= b.population * (mass(rows) * b.target)
}

pub open spec fn valid<K>(
    rows: Tapes<K>, selected: K, fixed: FixedCaps<K>, b: local::Budget,
) -> bool {
    local::valid(b) && selected_mass(rows, selected) > 0
    && (forall|i: int| 0 <= i < rows.len() && rows[i].0 != selected && rows[i].1 > 0
        ==> 0 <= #[trigger] fixed(rows[i].0) <= b.denominator)
}

pub open spec fn local_target<K>(
    rows: Tapes<K>, selected: K, fixed: FixedCaps<K>, b: local::Budget,
) -> int {
    mass(rows) * b.target - other_weighted(rows, selected, fixed)
}

pub open spec fn scaled_local(b: local::Budget, weight: int, target: int) -> local::Budget {
    local::Budget {
        population: b.population,
        denominator: weight * b.denominator,
        target,
        known_packet: weight * b.known_packet,
        real_exterior: weight * b.real_exterior,
        ideal_exterior: weight * b.ideal_exterior,
        real_uncovered: weight * b.real_uncovered,
        ideal_uncovered: weight * b.ideal_uncovered,
    }
}

pub open spec fn maximum_bad<K>(
    rows: Tapes<K>, selected: K, fixed: FixedCaps<K>, b: local::Budget,
) -> Option<int> {
    let weight = selected_mass(rows, selected);
    let target = local_target(rows, selected, fixed, b);
    let scaled = scaled_local(b, weight, target);
    if target < 0 {
        None
    } else if target >= scaled.denominator {
        Some(b.population)
    } else {
        local::maximum_bad(scaled)
    }
}

pub proof fn split_original<K>(
    rows: Tapes<K>, selected: K, fixed: FixedCaps<K>, b: local::Budget, bad: int,
)
    ensures
        0 <= selected_mass(rows, selected) <= mass(rows),
        original_numerator(rows, selected, fixed, b, bad)
            == selected_mass(rows, selected) * local::scaled_cap(b, bad)
                + b.population * other_weighted(rows, selected, fixed),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let tail = rows.drop_last();
        assert(tail.len() + 1 == rows.len());
        split_original(tail, selected, fixed, b, bad);
        let (key, weight) = rows.last();
        let w = weight as int;
        let a = selected_mass(tail, selected);
        let o = other_weighted(tail, selected, fixed);
        let c = local::scaled_cap(b, bad);
        let n = b.population;
        let f = fixed(key);
        if key == selected {
            assert(w * c + (a * c + n * o) == (w + a) * c + n * o) by (nonlinear_arith);
        } else {
            assert(w * (n * f) + (a * c + n * o) == a * c + n * (w * f + o))
                by (nonlinear_arith);
        }
    }
}

proof fn scale_min(a: int, b: int, w: int)
    requires w >= 0,
    ensures w * local::smaller(a, b) == local::smaller(w * a, w * b),
{
    if a <= b {
        lemma_mul_inequality(a, b, w);
        assert(w * a <= w * b) by (nonlinear_arith) requires a * w <= b * w;
    } else {
        lemma_mul_inequality(b, a, w);
        assert(w * b <= w * a) by (nonlinear_arith) requires b * w <= a * w;
    }
}

proof fn scale_rate(x: int, d: int, w: int)
    requires 0 <= x <= d, w > 0,
    ensures 0 <= w * x <= w * d,
{
    lemma_mul_inequality(0, x, w);
    lemma_mul_inequality(x, d, w);
    assert(0 <= w * x <= w * d) by (nonlinear_arith)
        requires 0 * w <= x * w, x * w <= d * w;
}

proof fn scaled_bounds(b: local::Budget, w: int, t: int, bad: int)
    requires local::valid(b), w > 0, 0 <= bad <= b.population,
    ensures
        scaled_local(b, w, t).denominator > 0,
        0 <= t <= scaled_local(b, w, t).denominator ==> local::valid(scaled_local(b, w, t)),
        0 <= local::scaled_cap(scaled_local(b, w, t), bad)
            <= b.population * scaled_local(b, w, t).denominator,
        local::scaled_cap(scaled_local(b, w, t), bad) == w * local::scaled_cap(b, bad),
{
    let n = b.population;
    let d = b.denominator;
    let q = b.known_packet;
    let f = local::fixed_charge(b);
    let s = scaled_local(b, w, t);
    scale_rate(q, d, w);
    scale_rate(b.real_exterior, d, w);
    scale_rate(b.ideal_exterior, d, w);
    scale_rate(b.real_uncovered, d, w);
    scale_rate(b.ideal_uncovered, d, w);

    assert(n * d >= 0 && n * q >= 0 && bad * d >= 0 && n * f >= 0 && w * d > 0)
        by (nonlinear_arith) requires n > 0, d > 0, q >= 0, bad >= 0, f >= 0, w > 0;
    let packet = local::smaller(n * q, bad * d);
    scale_min(n * q, bad * d, w);
    scale_min(n * d, packet + n * f, w);
    assert(local::fixed_charge(s) == w * f) by (nonlinear_arith)
        requires f == b.real_exterior + b.ideal_exterior + b.real_uncovered + b.ideal_uncovered,
            local::fixed_charge(s) == w * b.real_exterior + w * b.ideal_exterior
                + w * b.real_uncovered + w * b.ideal_uncovered;
    assert(n * (w * d) == w * (n * d) && n * (w * q) == w * (n * q)
        && bad * (w * d) == w * (bad * d)) by (nonlinear_arith);
    assert(w * packet + n * (w * f) == w * (packet + n * f)) by (nonlinear_arith);
    assert(w * local::scaled_cap(b, bad) >= 0) by (nonlinear_arith)
        requires w > 0, local::scaled_cap(b, bad) >= 0;
}

pub proof fn exact_count<K>(
    rows: Tapes<K>, selected: K, fixed: FixedCaps<K>, b: local::Budget, bad: int,
)
    requires valid(rows, selected, fixed, b), 0 <= bad <= b.population,
    ensures original_fits(rows, selected, fixed, b, bad) <==> match maximum_bad(rows, selected, fixed, b) {
        Some(limit) => bad <= limit,
        None => false,
    },
{
    let n = b.population;
    let w = selected_mass(rows, selected);
    let t = local_target(rows, selected, fixed, b);
    let o = other_weighted(rows, selected, fixed);
    let m = mass(rows);
    let s = scaled_local(b, w, t);
    split_original(rows, selected, fixed, b, bad);
    scaled_bounds(b, w, t, bad);
    assert(n * t + n * o == n * (m * b.target)) by (nonlinear_arith)
        requires t == m * b.target - o;
    assert(original_fits(rows, selected, fixed, b, bad) <==> local::fits(s, bad));

    if t < 0 {
        assert(n * t < 0) by (nonlinear_arith) requires n > 0, t < 0;
    } else if t >= s.denominator {
        lemma_mul_inequality(s.denominator, t, n);
        assert(n * s.denominator <= n * t) by (nonlinear_arith)
            requires s.denominator * n <= t * n;
    } else {
        local::exact_count(s, bad);
    }
}

pub proof fn maximum_in_domain<K>(rows: Tapes<K>, selected: K, fixed: FixedCaps<K>, b: local::Budget)
    requires valid(rows, selected, fixed, b),
    ensures match maximum_bad(rows, selected, fixed, b) {
        Some(limit) => 0 <= limit <= b.population && original_fits(rows, selected, fixed, b, limit)
            && (limit < b.population ==> !original_fits(rows, selected, fixed, b, limit + 1)),
        None => !original_fits(rows, selected, fixed, b, 0),
    },
{
    let w = selected_mass(rows, selected);
    let t = local_target(rows, selected, fixed, b);
    let s = scaled_local(b, w, t);
    scaled_bounds(b, w, t, 0);
    if 0 <= t < s.denominator {
        local::maximum_in_domain(s);
    }
    match maximum_bad(rows, selected, fixed, b) {
        Some(limit) => {
            exact_count(rows, selected, fixed, b, limit);
            if limit < b.population {
                exact_count(rows, selected, fixed, b, limit + 1);
            }
        },
        None => exact_count(rows, selected, fixed, b, 0),
    }
}

pub type TapeBudgets<K> = spec_fn(K) -> local::Budget;
pub type Counts<K> = spec_fn(K) -> int;

// The numerator here uses a shared original population and denominator
// across budgets. Its denominator is the population times the common
// denominator times the sum of the original occurrence weights.
pub open spec fn joint_numerator<K>(rows: Tapes<K>, budgets: TapeBudgets<K>, counts: Counts<K>) -> int
    decreases rows.len(),
{
    if rows.len() == 0 {
        0
    } else {
        let (key, weight) = rows.last();
        weight as int * local::scaled_cap(budgets(key), counts(key))
            + joint_numerator(rows.drop_last(), budgets, counts)
    }
}

pub open spec fn pointwise_le<K>(rows: Tapes<K>, a: Counts<K>, b: Counts<K>) -> bool {
    forall|i: int| 0 <= i < rows.len() && rows[i].1 > 0
        ==> #[trigger] a(rows[i].0) <= #[trigger] b(rows[i].0)
}

proof fn cap_monotone(b: local::Budget, low: int, high: int)
    requires b.denominator > 0, low <= high,
    ensures local::scaled_cap(b, low) <= local::scaled_cap(b, high),
{
    lemma_mul_inequality(low, high, b.denominator);
}

pub proof fn joint_monotone<K>(rows: Tapes<K>, budgets: TapeBudgets<K>, low: Counts<K>, high: Counts<K>)
    requires
        forall|i: int| 0 <= i < rows.len() && rows[i].1 > 0
            ==> #[trigger] budgets(rows[i].0).denominator > 0,
        pointwise_le(rows, low, high),
    ensures joint_numerator(rows, budgets, low) <= joint_numerator(rows, budgets, high),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let tail = rows.drop_last();
        assert(tail.len() + 1 == rows.len());
        assert forall|i: int| 0 <= i < tail.len() && tail[i].1 > 0
            implies #[trigger] budgets(tail[i].0).denominator > 0 by {
            assert(tail[i] == rows[i]);
        }
        assert forall|i: int| 0 <= i < tail.len() && tail[i].1 > 0
            implies #[trigger] low(tail[i].0) <= #[trigger] high(tail[i].0) by {
            assert(tail[i] == rows[i]);
        }
        joint_monotone(tail, budgets, low, high);
        let (key, weight) = rows.last();
        assert(rows[rows.len()-1] == rows.last());
        let w = weight as int;
        let a = local::scaled_cap(budgets(key), low(key));
        let b = local::scaled_cap(budgets(key), high(key));
        if weight > 0 {
            cap_monotone(budgets(key), low(key), high(key));
            lemma_mul_inequality(a, b, w);
            assert(w * a <= w * b) by (nonlinear_arith)
                requires a * w <= b * w;
        } else {
            assert(w * a == 0 && w * b == 0) by (nonlinear_arith) requires w == 0;
        }
        assert(joint_numerator(rows, budgets, low) == w * a + joint_numerator(tail, budgets, low));
        assert(joint_numerator(rows, budgets, high) == w * b + joint_numerator(tail, budgets, high));
    }
}

pub open spec fn minimal_counts<K>(known_bad: Counts<K>, floor: int) -> Counts<K> {
    |key: K| if known_bad(key) < floor { floor } else { known_bad(key) }
}

pub open spec fn class_valid<K>(
    rows: Tapes<K>, budgets: TapeBudgets<K>, known_bad: Counts<K>, n: int, d: int,
) -> bool {
    n > 0 && d > 0 && mass(rows) > 0
    && (forall|i: int| 0 <= i < rows.len() && rows[i].1 > 0 ==> {
        let b = #[trigger] budgets(rows[i].0);
        local::valid(b) && b.population == n && b.denominator == d
    })
    && (forall|i: int| 0 <= i < rows.len() && rows[i].1 > 0
        ==> 0 <= #[trigger] known_bad(rows[i].0) <= n)
}

pub open spec fn honors<K>(
    rows: Tapes<K>, known_bad: Counts<K>, floor: int, candidate: Counts<K>, n: int,
) -> bool {
    forall|i: int| 0 <= i < rows.len() && rows[i].1 > 0
        ==> floor <= #[trigger] candidate(rows[i].0) <= n
            && known_bad(rows[i].0) <= candidate(rows[i].0)
}

pub open spec fn joint_fits<K>(
    rows: Tapes<K>, budgets: TapeBudgets<K>, candidate: Counts<K>, n: int, target: int,
) -> bool {
    joint_numerator(rows, budgets, candidate) <= n * (mass(rows) * target)
}

pub open spec fn extend_unchanged<K>(
    budgets: TapeBudgets<K>, counts: Counts<K>, n: int,
) -> Counts<K> {
    |key: K| if local::scaled_cap(budgets(key), n) == local::scaled_cap(budgets(key), counts(key)) {
        n
    } else {
        counts(key)
    }
}

pub proof fn extension_preserves_aggregate<K>(
    rows: Tapes<K>, budgets: TapeBudgets<K>, counts: Counts<K>, n: int,
)
    ensures joint_numerator(rows, budgets, extend_unchanged(budgets, counts, n))
        == joint_numerator(rows, budgets, counts),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let tail = rows.drop_last();
        extension_preserves_aggregate(tail, budgets, counts, n);
        let (key, weight) = rows.last();
        let extended = extend_unchanged(budgets, counts, n);
        assert(local::scaled_cap(budgets(key), extended(key))
            == local::scaled_cap(budgets(key), counts(key)));
    }
}

pub proof fn extension_preserves_floor<K>(
    rows: Tapes<K>, budgets: TapeBudgets<K>, known_bad: Counts<K>,
    counts: Counts<K>, floor: int, n: int,
)
    requires honors(rows, known_bad, floor, counts, n),
    ensures honors(rows, known_bad, floor, extend_unchanged(budgets, counts, n), n),
{
    let extended = extend_unchanged(budgets, counts, n);
    assert forall|i: int| 0 <= i < rows.len() && rows[i].1 > 0
        implies floor <= #[trigger] extended(rows[i].0) <= n
            && known_bad(rows[i].0) <= extended(rows[i].0) by {
        let key = rows[i].0;
        assert(floor <= counts(key) <= n && known_bad(key) <= counts(key));
    }
}

pub open spec fn feasible<K>(
    rows: Tapes<K>, budgets: TapeBudgets<K>, known_bad: Counts<K>, floor: int, n: int, target: int,
) -> bool {
    exists|candidate: Counts<K>|
        #[trigger] honors(rows, known_bad, floor, candidate, n)
        && #[trigger] joint_fits(rows, budgets, candidate, n, target)
}

pub proof fn lower_infeasibility<K>(
    rows: Tapes<K>, budgets: TapeBudgets<K>, known_bad: Counts<K>,
    floor: int, candidate: Counts<K>, n: int, d: int, target: int,
)
    requires
        class_valid(rows, budgets, known_bad, n, d), 0 <= floor <= n, 0 <= target <= d,
        honors(rows, known_bad, floor, candidate, n),
        !joint_fits(rows, budgets, minimal_counts(known_bad, floor), n, target),
    ensures !joint_fits(rows, budgets, candidate, n, target),
{
    let min = minimal_counts(known_bad, floor);
    assert forall|i: int| 0 <= i < rows.len() && rows[i].1 > 0
        implies #[trigger] min(rows[i].0) <= #[trigger] candidate(rows[i].0) by {
        let key = rows[i].0;
        assert(floor <= candidate(key) && known_bad(key) <= candidate(key));
    }
    assert forall|i: int| 0 <= i < rows.len() && rows[i].1 > 0
        implies #[trigger] budgets(rows[i].0).denominator > 0 by {}
    joint_monotone(rows, budgets, min, candidate);
}

pub proof fn joint_feasibility<K>(
    rows: Tapes<K>, budgets: TapeBudgets<K>, known_bad: Counts<K>, floor: int, n: int, d: int, target: int,
)
    requires class_valid(rows, budgets, known_bad, n, d), 0 <= floor <= n, 0 <= target <= d,
    ensures feasible(rows, budgets, known_bad, floor, n, target)
        <==> joint_fits(rows, budgets, minimal_counts(known_bad, floor), n, target),
{
    let min = minimal_counts(known_bad, floor);
    if joint_fits(rows, budgets, min, n, target) {
        assert forall|i: int| 0 <= i < rows.len() && rows[i].1 > 0
            implies floor <= #[trigger] min(rows[i].0) <= n
                && #[trigger] known_bad(rows[i].0) <= min(rows[i].0) by {}
        assert(honors(rows, known_bad, floor, min, n));
        assert(feasible(rows, budgets, known_bad, floor, n, target));
    } else {
        if feasible(rows, budgets, known_bad, floor, n, target) {
            let candidate = choose|candidate: Counts<K>|
                #[trigger] honors(rows, known_bad, floor, candidate, n)
                && #[trigger] joint_fits(rows, budgets, candidate, n, target);
            lower_infeasibility(rows, budgets, known_bad, floor, candidate, n, d, target);
        }
    }
}

pub proof fn greatest_joint_floor<K>(
    rows: Tapes<K>, budgets: TapeBudgets<K>, known_bad: Counts<K>,
    best: int, other: int, n: int, d: int, target: int,
)
    requires
        class_valid(rows, budgets, known_bad, n, d), 0 <= best <= n, 0 <= other <= n,
        0 <= target <= d,
        joint_fits(rows, budgets, minimal_counts(known_bad, best), n, target),
        best < n ==> !joint_fits(rows, budgets, minimal_counts(known_bad, best + 1), n, target),
    ensures
        feasible(rows, budgets, known_bad, best, n, target),
        other > best ==> !feasible(rows, budgets, known_bad, other, n, target),
{
    joint_feasibility(rows, budgets, known_bad, best, n, d, target);
    if other > best {
        let next = minimal_counts(known_bad, best + 1);
        let higher = minimal_counts(known_bad, other);
        assert forall|i: int| 0 <= i < rows.len() && rows[i].1 > 0
            implies best + 1 <= #[trigger] higher(rows[i].0) <= n
                && #[trigger] known_bad(rows[i].0) <= higher(rows[i].0) by {}
        assert(honors(rows, known_bad, best + 1, higher, n));
        lower_infeasibility(rows, budgets, known_bad, best + 1, higher, n, d, target);
        joint_feasibility(rows, budgets, known_bad, other, n, d, target);
    }
}

} // verus!
