//! Exact maximum of a common weighted tape cap over simultaneous intervals.
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

pub struct Tape {
    pub lower: int,
    pub upper: int,
    pub cap: int,
}

pub open spec fn smaller(a: int, b: int) -> int {
    if a <= b { a } else { b }
}

pub open spec fn lower(rows: Seq<Tape>, k: nat) -> int
    decreases k,
{
    if k == 0 { 0 } else { lower(rows, (k-1) as nat) + rows[k-1].lower }
}

pub open spec fn room(rows: Seq<Tape>, k: nat) -> int
    decreases k,
{
    if k == 0 {
        0
    } else {
        room(rows, (k-1) as nat) + rows[k-1].upper - rows[k-1].lower
    }
}

pub open spec fn mass(p: Seq<int>, k: nat) -> int
    decreases k,
{
    if k == 0 { 0 } else { mass(p, (k-1) as nat) + p[k-1] }
}

pub open spec fn valid(rows: Seq<Tape>, weight_denom: int, cap_denom: int) -> bool {
    weight_denom > 0 && cap_denom > 0
    && lower(rows, rows.len()) <= weight_denom
        <= lower(rows, rows.len()) + room(rows, rows.len())
    && (forall|i: int| 0 <= i < rows.len() ==> {
        let row = #[trigger] rows[i];
        0 <= row.lower <= row.upper <= weight_denom && 0 <= row.cap <= cap_denom
    })
    && (forall|i: int| 0 < i < rows.len() ==> (#[trigger] rows[i]).cap <= rows[i-1].cap)
}

pub open spec fn feasible(rows: Seq<Tape>, p: Seq<int>, weight_denom: int) -> bool {
    p.len() == rows.len() && mass(p, p.len()) == weight_denom
    && (forall|i: int| 0 <= i < rows.len()
        ==> rows[i].lower <= #[trigger] p[i] <= rows[i].upper)
}

pub open spec fn packed(rows: Seq<Tape>, surplus: int, k: nat) -> int {
    smaller(surplus, room(rows, k))
}

pub open spec fn greedy(rows: Seq<Tape>, weight_denom: int) -> Seq<int> {
    let surplus = weight_denom - lower(rows, rows.len());
    Seq::new(rows.len(), |i: int|
        rows[i].lower + packed(rows, surplus, (i+1) as nat) - packed(rows, surplus, i as nat))
}

pub open spec fn dot(rows: Seq<Tape>, p: Seq<int>, k: nat) -> int
    decreases k,
{
    if k == 0 { 0 } else { dot(rows, p, (k-1) as nat) + p[k-1] * rows[k-1].cap }
}

pub open spec fn weighted_gap(p: Seq<int>, gaps: Seq<int>, k: nat) -> int
    decreases k,
{
    if k == 0 { 0 } else { weighted_gap(p, gaps, (k-1) as nat) + p[k-1] * gaps[k-1] }
}

pub open spec fn worst_cap(rows: Seq<Tape>, weight_denom: int) -> int {
    dot(rows, greedy(rows, weight_denom), rows.len())
}

proof fn greedy_prefix(rows: Seq<Tape>, wd: int, cd: int, k: nat)
    requires valid(rows, wd, cd), k <= rows.len(),
    ensures mass(greedy(rows, wd), k) == lower(rows, k)
        + packed(rows, wd - lower(rows, rows.len()), k),
    decreases k,
{
    if k > 0 {
        greedy_prefix(rows, wd, cd, (k-1) as nat);
        let g = greedy(rows, wd);
        assert(g[k-1] == rows[k-1].lower
            + packed(rows, wd - lower(rows, rows.len()), k)
            - packed(rows, wd - lower(rows, rows.len()), (k-1) as nat));
    }
}

pub proof fn greedy_feasible(rows: Seq<Tape>, wd: int, cd: int)
    requires valid(rows, wd, cd),
    ensures feasible(rows, greedy(rows, wd), wd),
{
    let g = greedy(rows, wd);
    let s = wd - lower(rows, rows.len());
    assert(g.len() == rows.len());
    greedy_prefix(rows, wd, cd, rows.len());
    assert forall|i: int| 0 <= i < rows.len()
        implies rows[i].lower <= #[trigger] g[i] <= rows[i].upper by {
        let a = room(rows, i as nat);
        let b = room(rows, (i+1) as nat);
        assert(b == a + rows[i].upper - rows[i].lower);
        assert(0 <= smaller(s, b) - smaller(s, a) <= b-a);
    }
}

proof fn prefix_within(rows: Seq<Tape>, p: Seq<int>, wd: int, k: nat)
    requires feasible(rows, p, wd), k <= rows.len(),
    ensures 0 <= mass(p, k)-lower(rows, k) <= room(rows, k),
    decreases k,
{
    if k > 0 {
        prefix_within(rows, p, wd, (k-1) as nat);
        assert(rows[k-1].lower <= p[k-1] <= rows[k-1].upper);
    }
}

proof fn added_mass_monotone(rows: Seq<Tape>, p: Seq<int>, wd: int, i: nat, j: nat)
    requires feasible(rows, p, wd), i <= j <= rows.len(),
    ensures mass(p, i)-lower(rows, i) <= mass(p, j)-lower(rows, j),
    decreases j,
{
    if j > i {
        added_mass_monotone(rows, p, wd, i, (j-1) as nat);
        assert(rows[j-1].lower <= p[j-1]);
    }
}

pub proof fn greedy_dominates_prefix(rows: Seq<Tape>, p: Seq<int>, wd: int, cd: int, k: nat)
    requires valid(rows, wd, cd), feasible(rows, p, wd), k <= rows.len(),
    ensures mass(p, k) <= mass(greedy(rows, wd), k),
{
    prefix_within(rows, p, wd, k);
    added_mass_monotone(rows, p, wd, k, rows.len());
    greedy_prefix(rows, wd, cd, k);
}

// Discrete summation by parts. The difference at each newly included row
// uses its own cap, and the earlier prefix keeps a nonnegative surplus
// at the previous (weakly greater) cap.
proof fn cap_weighted_prefix(rows: Seq<Tape>, p: Seq<int>, wd: int, cd: int, k: nat)
    requires valid(rows, wd, cd), feasible(rows, p, wd), 0 < k <= rows.len(),
    ensures dot(rows, p, k) + rows[k-1].cap * (mass(greedy(rows, wd), k)-mass(p, k))
        <= dot(rows, greedy(rows, wd), k),
    decreases k,
{
    let g = greedy(rows, wd);
    let last = k-1;
    let prev = last as nat;
    let c = rows[last].cap;
    let surplus = mass(g, prev)-mass(p, prev);
    let a = g[last];
    let b = p[last];
    if k > 1 {
        cap_weighted_prefix(rows, p, wd, cd, prev);
        greedy_dominates_prefix(rows, p, wd, cd, prev);
        assert(c <= rows[k-2].cap);
        lemma_mul_inequality(c, rows[k-2].cap, surplus);
    } else {
        assert(surplus == 0);
        assert(dot(rows, p, prev) == dot(rows, g, prev));
    }
    assert(dot(rows, p, prev) + c*surplus <= dot(rows, g, prev));
    assert(mass(g, k)-mass(p, k) == surplus + a-b);
    assert(b*c + c*(surplus + a-b) == c*surplus + a*c) by (nonlinear_arith);
}

pub proof fn greedy_maximizes(rows: Seq<Tape>, p: Seq<int>, wd: int, cd: int)
    requires valid(rows, wd, cd), feasible(rows, p, wd),
    ensures feasible(rows, greedy(rows, wd), wd), dot(rows, p, rows.len()) <= worst_cap(rows, wd),
{
    greedy_feasible(rows, wd, cd);
    if rows.len() > 0 {
        cap_weighted_prefix(rows, p, wd, cd, rows.len());
    }
}

proof fn gap_bound(rows: Seq<Tape>, p: Seq<int>, gaps: Seq<int>, wd: int, cd: int, k: nat)
    requires valid(rows, wd, cd), feasible(rows, p, wd), gaps.len() == rows.len(), k <= rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> -rows[i].cap <= #[trigger] gaps[i] <= rows[i].cap,
    ensures -dot(rows, p, k) <= weighted_gap(p, gaps, k) <= dot(rows, p, k),
        0 <= dot(rows, p, k) <= cd * mass(p, k),
    decreases k,
{
    if k > 0 {
        let last = k-1;
        let prev = last as nat;
        gap_bound(rows, p, gaps, wd, cd, prev);
        let weight = p[last];
        let cap = rows[last].cap;
        let gap = gaps[last];
        assert(0 <= weight && 0 <= cap <= cd && -cap <= gap <= cap);
        lemma_mul_inequality(-cap, gap, weight);
        lemma_mul_inequality(gap, cap, weight);
        lemma_mul_inequality(0, cap, weight);
        lemma_mul_inequality(cap, cd, weight);
        assert(-(weight * cap) <= weight * gap <= weight * cap <= cd * weight
            && 0 <= weight * cap) by (nonlinear_arith)
            requires (-cap) * weight <= gap * weight <= cap * weight <= cd * weight,
                0 * weight <= cap * weight;
        assert(cd * mass(p, k) == cd * mass(p, prev) + cd * weight) by (nonlinear_arith)
            requires mass(p, k) == mass(p, prev) + weight;
    }
}

pub proof fn common_weighted_interval(rows: Seq<Tape>, p: Seq<int>, gaps: Seq<int>, wd: int, cd: int)
    requires valid(rows, wd, cd), feasible(rows, p, wd), gaps.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> -rows[i].cap <= #[trigger] gaps[i] <= rows[i].cap,
    ensures
        -dot(rows, p, rows.len()) <= weighted_gap(p, gaps, rows.len()) <= dot(rows, p, rows.len()),
        dot(rows, p, rows.len()) <= worst_cap(rows, wd) <= cd * wd,
        feasible(rows, greedy(rows, wd), wd),
{
    greedy_maximizes(rows, p, wd, cd);
    gap_bound(rows, p, gaps, wd, cd, rows.len());
    gap_bound(rows, greedy(rows, wd), gaps, wd, cd, rows.len());
}

pub proof fn sharp_abstract_gaps(rows: Seq<Tape>, wd: int, cd: int)
    requires valid(rows, wd, cd),
    ensures ({
        let g = greedy(rows, wd);
        let gaps = Seq::new(rows.len(), |i: int| rows[i].cap);
        &&& feasible(rows, g, wd)
        &&& weighted_gap(g, gaps, rows.len()) == worst_cap(rows, wd)
    }),
{
    greedy_feasible(rows, wd, cd);
    cap_gaps_prefix(rows, greedy(rows, wd), rows.len());
}

proof fn cap_gaps_prefix(rows: Seq<Tape>, p: Seq<int>, k: nat)
    requires k <= rows.len(), p.len() == rows.len(),
    ensures weighted_gap(p, Seq::new(rows.len(), |i: int| rows[i].cap), k) == dot(rows, p, k),
    decreases k,
{
    if k > 0 {
        cap_gaps_prefix(rows, p, (k-1) as nat);
    }
}

pub struct RealTape {
    pub lower: real,
    pub upper: real,
    pub cap: real,
}

pub open spec fn real_mass(p: Seq<real>, k: nat) -> real
    decreases k,
{
    if k == 0 { 0real } else { real_mass(p, (k-1) as nat) + p[k-1] }
}

pub open spec fn real_dot(rows: Seq<RealTape>, p: Seq<real>, k: nat) -> real
    decreases k,
{
    if k == 0 { 0real } else { real_dot(rows, p, (k-1) as nat) + rows[k-1].cap * p[k-1] }
}

pub open spec fn threshold_choice(row: RealTape, threshold: real) -> real {
    if row.cap >= threshold { row.upper } else { row.lower }
}

pub open spec fn threshold_sum(rows: Seq<RealTape>, threshold: real, k: nat) -> real
    decreases k,
{
    if k == 0 {
        0real
    } else {
        threshold_sum(rows, threshold, (k-1) as nat)
            + (rows[k-1].cap-threshold) * threshold_choice(rows[k-1], threshold)
    }
}

pub open spec fn within_real(rows: Seq<RealTape>, p: Seq<real>) -> bool {
    p.len() == rows.len()
    && (forall|i: int| 0 <= i < rows.len()
        ==> rows[i].lower <= #[trigger] p[i] <= rows[i].upper)
}

pub open spec fn threshold_filled(rows: Seq<RealTape>, p: Seq<real>, threshold: real) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> {
        let weight = #[trigger] p[i];
        &&& rows[i].cap > threshold ==> weight == rows[i].upper
        &&& rows[i].cap < threshold ==> weight == rows[i].lower
    }
}

proof fn threshold_prefix(rows: Seq<RealTape>, p: Seq<real>, threshold: real, k: nat)
    requires within_real(rows, p), k <= rows.len(),
    ensures
        real_dot(rows, p, k) <= threshold * real_mass(p, k) + threshold_sum(rows, threshold, k),
        threshold_filled(rows, p, threshold) ==>
            real_dot(rows, p, k) == threshold * real_mass(p, k) + threshold_sum(rows, threshold, k),
    decreases k,
{
    if k > 0 {
        let prev = (k-1) as nat;
        threshold_prefix(rows, p, threshold, prev);
        let row = rows[k-1];
        let weight = p[k-1];
        let c = row.cap;
        let endpoint = threshold_choice(row, threshold);
        assert(row.lower <= weight <= row.upper);
        if c >= threshold {
            assert((c-threshold)*weight <= (c-threshold)*endpoint) by (nonlinear_arith)
                requires c >= threshold, weight <= endpoint;
        } else {
            assert((c-threshold)*weight <= (c-threshold)*endpoint) by (nonlinear_arith)
                requires c < threshold, endpoint <= weight;
        }
        if threshold_filled(rows, p, threshold) {
            assert(c == threshold || weight == endpoint);
            assert((c-threshold)*weight == (c-threshold)*endpoint) by (nonlinear_arith)
                requires c == threshold || weight == endpoint;
        }
        assert(c * weight == threshold * weight + (c-threshold)*weight) by (nonlinear_arith);
        assert(threshold * real_mass(p, k)
            == threshold * real_mass(p, prev) + threshold * weight) by (nonlinear_arith)
            requires real_mass(p, k) == real_mass(p, prev) + weight;
    }
}

pub proof fn real_threshold_bound(rows: Seq<RealTape>, p: Seq<real>, threshold: real)
    requires within_real(rows, p), real_mass(p, p.len()) == 1real,
    ensures
        real_dot(rows, p, rows.len()) <= threshold + threshold_sum(rows, threshold, rows.len()),
        threshold_filled(rows, p, threshold) ==>
            real_dot(rows, p, rows.len()) == threshold + threshold_sum(rows, threshold, rows.len()),
{
    threshold_prefix(rows, p, threshold, rows.len());
}

pub open spec fn caps_increase(low: Seq<RealTape>, high: Seq<RealTape>) -> bool {
    low.len() == high.len()
    && (forall|i: int| 0 <= i < low.len() ==> {
        let a = #[trigger] low[i];
        let b = #[trigger] high[i];
        &&& 0real <= a.lower
        &&& a.lower == b.lower
        &&& a.upper == b.upper
        &&& a.cap <= b.cap
    })
}

proof fn increasing_dot(low: Seq<RealTape>, high: Seq<RealTape>, p: Seq<real>, k: nat)
    requires caps_increase(low, high), within_real(low, p), k <= low.len(),
    ensures real_dot(low, p, k) <= real_dot(high, p, k),
    decreases k,
{
    if k > 0 {
        increasing_dot(low, high, p, (k-1) as nat);
        let a = low[k-1];
        let b = high[k-1];
        let w = p[k-1];
        assert(0real <= a.lower <= w && a.cap <= b.cap);
        assert(a.cap * w <= b.cap * w) by (nonlinear_arith) requires w >= 0real, a.cap <= b.cap;
    }
}

pub proof fn robust_monotone(
    low: Seq<RealTape>, high: Seq<RealTape>, low_max: Seq<real>, high_max: Seq<real>,
    low_threshold: real, high_threshold: real,
)
    requires
        caps_increase(low, high),
        within_real(low, low_max), real_mass(low_max, low_max.len()) == 1real,
        within_real(high, high_max), real_mass(high_max, high_max.len()) == 1real,
        threshold_filled(low, low_max, low_threshold),
        threshold_filled(high, high_max, high_threshold),
    ensures
        real_dot(low, low_max, low.len()) <= real_dot(high, high_max, high.len()),
        low_threshold + threshold_sum(low, low_threshold, low.len())
            <= high_threshold + threshold_sum(high, high_threshold, high.len()),
{
    assert forall|i: int| 0 <= i < high.len()
        implies high[i].lower <= #[trigger] low_max[i] <= high[i].upper by {
        assert(low[i].lower <= low_max[i] <= low[i].upper);
    }
    assert(within_real(high, low_max));
    increasing_dot(low, high, low_max, low.len());
    real_threshold_bound(low, low_max, low_threshold);
    real_threshold_bound(high, low_max, high_threshold);
    real_threshold_bound(high, high_max, high_threshold);
}

} // verus!
