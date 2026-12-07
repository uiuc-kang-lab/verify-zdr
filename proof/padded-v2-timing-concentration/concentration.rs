//! A common fixed-trace score at one of two elapsed-clock deadlines.
use crate::deadline as measured;
use vstd::prelude::*;

verus! {

pub type Atom = measured::Row;

pub open spec fn mass(rows: Seq<Atom>, event: spec_fn(Atom) -> bool) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 {
        0
    } else {
        let last = rows.last();
        mass(rows.drop_last(), event) + if event(last) { last.weight } else { 0 }
    }
}

pub open spec fn total(rows: Seq<Atom>) -> nat {
    mass(rows, |r: Atom| true)
}

pub open spec fn early(r: Atom, deadline: nat) -> bool {
    match r.elapsed {
        Some(t) => t <= deadline,
        None => false,
    }
}

pub open spec fn in_band(r: Atom, first: nat, last: nat) -> bool {
    match r.elapsed {
        Some(t) => first <= t <= last,
        None => false,
    }
}

pub open spec fn cdf(rows: Seq<Atom>, deadline: nat) -> nat {
    mass(rows, |r: Atom| early(r, deadline))
}

pub open spec fn late_or_never(rows: Seq<Atom>, deadline: nat) -> nat {
    mass(rows, |r: Atom| !early(r, deadline))
}

pub open spec fn band_mass(rows: Seq<Atom>, first: nat, last: nat) -> nat {
    mass(rows, |r: Atom| in_band(r, first, last))
}

proof fn event_subset(rows: Seq<Atom>, smaller: spec_fn(Atom) -> bool, larger: spec_fn(Atom) -> bool)
    requires forall|i: int| 0 <= i < rows.len() && smaller(#[trigger] rows[i]) ==> larger(rows[i]),
    ensures mass(rows, smaller) <= mass(rows, larger),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prev = rows.drop_last();
        assert forall|i: int| 0 <= i < prev.len() && smaller(#[trigger] prev[i]) implies larger(prev[i])
            by { assert(prev[i] == rows[i]); }
        event_subset(prev, smaller, larger);
        assert(rows.last() == rows[rows.len() - 1]);
    }
}

pub proof fn deadline_complement(rows: Seq<Atom>, deadline: nat)
    ensures cdf(rows, deadline) + late_or_never(rows, deadline) == total(rows),
    decreases rows.len(),
{
    if rows.len() > 0 {
        deadline_complement(rows.drop_last(), deadline);
        if early(rows.last(), deadline) {} else {}
    }
}

pub proof fn band_endpoints(a: nat, b: nat, first: nat, last: nat)
    requires a < b, first <= last, last - first <= b - a,
    ensures a < first || last <= b,
{}

pub proof fn band_at_deadline(rows: Seq<Atom>, a: nat, b: nat, first: nat, last: nat)
    requires a < b, first <= last, last - first <= b - a,
    ensures ({
        let inside = band_mass(rows, first, last);
        if a < first { cdf(rows, a) + inside <= total(rows) }
        else { inside <= cdf(rows, b) }
    }),
{
    band_endpoints(a, b, first, last);
    let band = |r: Atom| in_band(r, first, last);
    if a < first {
        let later = |r: Atom| !early(r, a);
        assert forall|i: int| 0 <= i < rows.len() && band(#[trigger] rows[i]) implies later(rows[i]) by {}
        event_subset(rows, band, later);
        deadline_complement(rows, a);
    } else {
        let before = |r: Atom| early(r, b);
        assert forall|i: int| 0 <= i < rows.len() && band(#[trigger] rows[i]) implies before(rows[i]) by {}
        event_subset(rows, band, before);
    }
}

pub open spec fn gap(real_trace: Seq<Atom>, ideal_trace: Seq<Atom>, deadline: nat) -> int {
    (cdf(real_trace, deadline) as int) * total(ideal_trace)
        - (cdf(ideal_trace, deadline) as int) * total(real_trace)
}

pub proof fn measured_counts(rows: Seq<measured::Row>, deadline: nat)
    ensures total(rows) == measured::mass(rows),
        cdf(rows, deadline) == measured::votes(rows, deadline),
    decreases rows.len(),
{
    if rows.len() > 0 {
        measured_counts(rows.drop_last(), deadline);
        if early(rows.last(), deadline) {} else {}
    }
}

pub proof fn measured_score(real_trace: Seq<measured::Row>, ideal_trace: Seq<measured::Row>, deadline: nat)
    ensures gap(real_trace, ideal_trace, deadline) == measured::score(real_trace, ideal_trace, deadline),
{
    measured_counts(real_trace, deadline);
    measured_counts(ideal_trace, deadline);
}

pub open spec fn absolute(x: int) -> nat {
    if x >= 0 { x as nat } else { (-x) as nat }
}

pub open spec fn lower_numerator(real_trace: Seq<Atom>, ideal_trace: Seq<Atom>, p: nat, q: nat, e: nat) -> int {
    let small = if p <= q { p } else { q };
    (small as int) * total(ideal_trace) - (e as int) * total(real_trace)
}

// p and q use the real denominator; e uses the ideal denominator.
// The score and its elapsed clock are fixed before choosing a deadline.
pub proof fn concentration_gap(real_trace: Seq<Atom>, ideal_trace: Seq<Atom>,
    a: nat, b: nat, first: nat, last: nat, p: nat, q: nat, e: nat,
)
    requires total(real_trace) > 0, total(ideal_trace) > 0,
        a < b, first <= last, last - first <= b - a,
        p <= cdf(real_trace, a),
        q <= late_or_never(real_trace, b),
        total(ideal_trace) <= band_mass(ideal_trace, first, last) + e,
    ensures ({
        let lower = lower_numerator(real_trace, ideal_trace, p, q, e);
        &&& a < first ==> gap(real_trace, ideal_trace, a)
            >= (p as int) * total(ideal_trace) - (e as int) * total(real_trace)
        &&& first <= a ==> -gap(real_trace, ideal_trace, b)
            >= (q as int) * total(ideal_trace) - (e as int) * total(real_trace)
        &&& exists|t: nat| (t == a || t == b)
            && lower <= absolute(#[trigger] gap(real_trace, ideal_trace, t))
    }),
{
    let m = total(real_trace);
    let n = total(ideal_trace);
    let small = if p <= q { p } else { q };
    band_at_deadline(ideal_trace, a, b, first, last);
    let t = if a < first { a } else { b };
    let x = cdf(real_trace, t);
    let y = cdf(ideal_trace, t);
    if a < first {
        assert(y <= e);
        assert(x as int * n - y as int * m >= p as int * n - e as int * m
            >= small as int * n - e as int * m) by(nonlinear_arith)
            requires y <= e, p <= x, small <= p;
        assert(gap(real_trace, ideal_trace, t) <= absolute(gap(real_trace, ideal_trace, t)));
    } else {
        deadline_complement(real_trace, b);
        assert(x + q <= m);
        assert(n <= y + e);
        assert(y as int * m - x as int * n >= q as int * n - e as int * m
            >= small as int * n - e as int * m) by(nonlinear_arith)
            requires x + q <= m, n <= y + e, small <= q;
        assert(-gap(real_trace, ideal_trace, t) <= absolute(gap(real_trace, ideal_trace, t)));
    }
    assert(lower_numerator(real_trace, ideal_trace, p, q, e)
        <= absolute(gap(real_trace, ideal_trace, t)));
}

// This statement uses the original measured rows, votes, and score.
// The existing candidate scan retains the same score at a measured time or zero.
pub proof fn measured_concentration(real_trace: Seq<measured::Row>, ideal_trace: Seq<measured::Row>,
    a: nat, b: nat, first: nat, last: nat, p: nat, q: nat, e: nat,
)
    requires measured::mass(real_trace) > 0, measured::mass(ideal_trace) > 0,
        a < b, first <= last, last - first <= b - a,
        p <= measured::votes(real_trace, a),
        measured::votes(real_trace, b) + q <= measured::mass(real_trace),
        measured::mass(ideal_trace) <= band_mass(ideal_trace, first, last) + e,
    ensures ({
        let r = measured::mass(real_trace);
        let i = measured::mass(ideal_trace);
        let min_tail = if p <= q { p } else { q };
        let lower = (min_tail as int) * i - (e as int) * r;
        &&& r * i > 0
        &&& exists|t: nat| (t == a || t == b) && {
            let score = #[trigger] measured::score(real_trace, ideal_trace, t);
            let cut = measured::cut(real_trace, ideal_trace, t);
            &&& lower <= absolute(score)
            &&& cut <= t && score == measured::score(real_trace, ideal_trace, cut)
        }
    }),
{
    measured_counts(real_trace, a);
    measured_counts(real_trace, b);
    measured_counts(ideal_trace, a);
    deadline_complement(real_trace, b);
    let r = measured::mass(real_trace);
    let i = measured::mass(ideal_trace);
    assert(r * i > 0) by(nonlinear_arith) requires r > 0, i > 0;
    concentration_gap(real_trace, ideal_trace, a, b, first, last, p, q, e);
    let t = choose|t: nat| (t == a || t == b)
        && lower_numerator(real_trace, ideal_trace, p, q, e) <= absolute(gap(real_trace, ideal_trace, t));
    measured_score(real_trace, ideal_trace, t);
    measured::candidate(real_trace, ideal_trace, t);
}

// If both deadlines pass an exact tolerance test, the real tail lower
// bounds and the ideal off-band allowance must fit that tolerance.
pub proof fn necessary_for_acceptance(real_trace: Seq<Atom>, ideal_trace: Seq<Atom>,
    a: nat, b: nat, first: nat, last: nat, p: nat, q: nat, e: nat, allowance: nat, precision: nat,
)
    requires total(real_trace) > 0, total(ideal_trace) > 0, precision > 0,
        a < b, first <= last, last - first <= b - a,
        p <= cdf(real_trace, a), q <= late_or_never(real_trace, b),
        total(ideal_trace) <= band_mass(ideal_trace, first, last) + e,
        absolute(gap(real_trace, ideal_trace, a)) * precision <= allowance * (total(real_trace) * total(ideal_trace)),
        absolute(gap(real_trace, ideal_trace, b)) * precision <= allowance * (total(real_trace) * total(ideal_trace)),
    ensures lower_numerator(real_trace, ideal_trace, p, q, e) * precision
        <= allowance * (total(real_trace) * total(ideal_trace)),
{
    concentration_gap(real_trace, ideal_trace, a, b, first, last, p, q, e);
    let t = choose|t: nat| (t == a || t == b)
        && lower_numerator(real_trace, ideal_trace, p, q, e) <= absolute(gap(real_trace, ideal_trace, t));
    let bound = absolute(gap(real_trace, ideal_trace, t));
    let lower = lower_numerator(real_trace, ideal_trace, p, q, e);
    assert(lower * precision <= bound * precision) by(nonlinear_arith) requires lower <= bound;
}

pub open spec fn two_atoms(first: nat, last: nat, p: nat, q: nat) -> Seq<Atom> {
    seq![Atom { elapsed: Some(first), weight: p }, Atom { elapsed: Some(last), weight: q }]
}

pub open spec fn heavy_atom(first: nat, last: nat, p: nat, q: nat) -> Seq<Atom> {
    seq![Atom { elapsed: Some(if p >= q { first } else { last }), weight: 1 }]
}

// A point ideal at the heavier atom attains the worst-deadline lower
// bound for the two-atom real law when there is no off-band ideal mass.
pub proof fn two_atoms_sharp(first: nat, last: nat, p: nat, q: nat, deadline: nat)
    requires first < last, p + q > 0,
    ensures ({
        let real_trace = two_atoms(first, last, p, q);
        let ideal_trace = heavy_atom(first, last, p, q);
        let small = if p <= q { p } else { q };
        &&& total(real_trace) == p + q && total(ideal_trace) == 1
        &&& absolute(gap(real_trace, ideal_trace, deadline)) <= small
        &&& absolute(gap(real_trace, ideal_trace, first)) == small
    }),
{
    let r = two_atoms(first, last, p, q);
    let i = heavy_atom(first, last, p, q);
    reveal_with_fuel(mass, 3);
    assert(total(r) == p + q && total(i) == 1);
    let middle = if p >= q { -(q as int) } else { p as int };
    assert(gap(r, i, first) == middle) by {
        assert(cdf(r, first) == p);
        assert(cdf(i, first) == if p >= q { 1nat } else { 0nat });
        assert((p as int) * 1 - cdf(i, first) as int * (p + q) == middle) by(nonlinear_arith)
            requires cdf(i, first) == if p >= q { 1nat } else { 0nat }, middle == if p >= q { -(q as int) } else { p as int };
    }
    let small = if p <= q { p } else { q };
    assert(absolute(middle) == small);
    if deadline < first {
        assert(cdf(r, deadline) == 0 && cdf(i, deadline) == 0);
        assert(gap(r, i, deadline) == 0) by(nonlinear_arith)
            requires gap(r, i, deadline) == 0int * 1 - 0int * (p + q);
    } else if last <= deadline {
        assert(cdf(r, deadline) == total(r) && cdf(i, deadline) == total(i));
        assert(gap(r, i, deadline) == 0) by(nonlinear_arith)
            requires gap(r, i, deadline) == (p + q) as int * 1 - 1int * (p + q);
    } else {
        assert(cdf(r, deadline) == cdf(r, first) && cdf(i, deadline) == cdf(i, first));
        assert(gap(r, i, deadline) == middle);
    }
}

pub open spec fn deadline_test(deadline: nat) -> spec_fn(Option<nat>) -> bool {
    |elapsed: Option<nat>| match elapsed {
        Some(t) => t <= deadline,
        None => false,
    }
}

pub open spec fn votes(rows: Seq<Atom>, test: spec_fn(Option<nat>) -> bool) -> nat {
    mass(rows, |r: Atom| test(r.elapsed))
}

pub open spec fn vote_gap(real_trace: Seq<Atom>, ideal_trace: Seq<Atom>,
    test: spec_fn(Option<nat>) -> bool,
) -> int {
    (votes(real_trace, test) as int) * total(ideal_trace)
        - (votes(ideal_trace, test) as int) * total(real_trace)
}

pub proof fn deadline_is_terminal_vote(real_trace: Seq<Atom>, ideal_trace: Seq<Atom>, deadline: nat)
    ensures vote_gap(real_trace, ideal_trace, deadline_test(deadline)) == gap(real_trace, ideal_trace, deadline),
{
    let vote = |r: Atom| deadline_test(deadline)(r.elapsed);
    let score = |r: Atom| early(r, deadline);
    assert(vote =~= score);
}

pub proof fn concentration_vote_witness(real_trace: Seq<Atom>, ideal_trace: Seq<Atom>,
    a: nat, b: nat, first: nat, last: nat, p: nat, q: nat, e: nat,
)
    requires total(real_trace) > 0, total(ideal_trace) > 0,
        a < b, first <= last, last - first <= b - a,
        p <= cdf(real_trace, a), q <= late_or_never(real_trace, b),
        total(ideal_trace) <= band_mass(ideal_trace, first, last) + e,
    ensures ({
        let denominator = total(real_trace) * total(ideal_trace);
        let lower = lower_numerator(real_trace, ideal_trace, p, q, e);
        &&& denominator > 0
        &&& exists|deadline: nat| (deadline == a || deadline == b)
            && lower <= absolute(#[trigger] vote_gap(real_trace, ideal_trace, deadline_test(deadline)))
    }),
{
    let m = total(real_trace);
    let n = total(ideal_trace);
    assert(m * n > 0) by(nonlinear_arith) requires m > 0, n > 0;
    concentration_gap(real_trace, ideal_trace, a, b, first, last, p, q, e);
    let deadline = choose|deadline: nat| (deadline == a || deadline == b)
        && lower_numerator(real_trace, ideal_trace, p, q, e) <= absolute(gap(real_trace, ideal_trace, deadline));
    deadline_is_terminal_vote(real_trace, ideal_trace, deadline);
}

pub proof fn two_duration_tests(first: nat, last: nat, real_total: nat, ideal_total: nat,
    real_first: nat, ideal_first: nat, test: spec_fn(Option<nat>) -> bool, deadline: nat,
)
    requires first <= deadline < last, 0 < real_total, 0 < ideal_total,
        real_first <= real_total, ideal_first <= ideal_total,
    ensures ({
        let real_trace = two_atoms(first, last, real_first, (real_total - real_first) as nat);
        let ideal_trace = two_atoms(first, last, ideal_first, (ideal_total - ideal_first) as nat);
        let diff = real_first as int * ideal_total - ideal_first as int * real_total;
        &&& total(real_trace) == real_total && total(ideal_trace) == ideal_total
        &&& absolute(vote_gap(real_trace, ideal_trace, test)) <= absolute(diff)
        &&& vote_gap(real_trace, ideal_trace, deadline_test(deadline)) == diff
    }),
{
    let r_late = (real_total - real_first) as nat;
    let i_late = (ideal_total - ideal_first) as nat;
    let r = two_atoms(first, last, real_first, r_late);
    let i = two_atoms(first, last, ideal_first, i_late);
    let diff = real_first as int * ideal_total - ideal_first as int * real_total;
    reveal_with_fuel(mass, 3);
    assert(total(r) == real_total && total(i) == ideal_total);
    assert(cdf(r, deadline) == real_first && cdf(i, deadline) == ideal_first);
    deadline_is_terminal_vote(r, i, deadline);
    if test(Some(first)) && test(Some(last)) {
        assert(votes(r, test) == real_total && votes(i, test) == ideal_total);
        assert(vote_gap(r, i, test) == 0) by(nonlinear_arith)
            requires vote_gap(r, i, test) == real_total as int * ideal_total - ideal_total as int * real_total;
    } else if test(Some(first)) {
        assert(votes(r, test) == real_first && votes(i, test) == ideal_first);
        assert(vote_gap(r, i, test) == diff);
    } else if test(Some(last)) {
        assert(votes(r, test) == r_late && votes(i, test) == i_late);
        assert(vote_gap(r, i, test) == -diff) by(nonlinear_arith)
            requires vote_gap(r, i, test) == r_late as int * ideal_total - i_late as int * real_total,
                r_late + real_first == real_total, i_late + ideal_first == ideal_total,
                diff == real_first as int * ideal_total - ideal_first as int * real_total;
        assert(absolute(-diff) == absolute(diff));
    } else {
        assert(votes(r, test) == 0 && votes(i, test) == 0);
        assert(vote_gap(r, i, test) == 0) by(nonlinear_arith)
            requires vote_gap(r, i, test) == 0int * ideal_total - 0int * real_total;
    }
}

}
