//! Deterministic credit from sound observations of distinct original units.
use vstd::prelude::*;
use vstd::set::{lemma_set_insert_len, lemma_set_empty_len};
use vstd::set_lib::{lemma_len_subset, lemma_set_disjoint_lens};

verus! {

pub enum Outcome {
    Passed,
    Flagged,
    Unresolved,
}

#[verifier::reject_recursive_types(U)]
pub struct Observation<U> {
    pub unit: U,
    pub outcome: Outcome,
}

pub open spec fn residual<U>(original: Set<U>, known_good: Set<U>, known_bad: Set<U>) -> Set<U> {
    original.difference(known_good + known_bad)
}

pub open spec fn good_units<U>(units: Set<U>, good: spec_fn(U) -> bool) -> Set<U> {
    units.filter(good)
}

pub open spec fn bad_units<U>(units: Set<U>, good: spec_fn(U) -> bool) -> Set<U> {
    units.filter(|u: U| !good(u))
}

pub open spec fn sound_census<U>(original: Set<U>, known_good: Set<U>, known_bad: Set<U>,
    good: spec_fn(U) -> bool,
) -> bool {
    known_good.subset_of(good_units(original, good))
        && known_bad.subset_of(bad_units(original, good))
}

pub open spec fn distinct_passes<U>(observations: Seq<Observation<U>>) -> Set<U>
    decreases observations.len(),
{
    if observations.len() == 0 {
        Set::empty()
    } else {
        let before = distinct_passes(observations.drop_last());
        let last = observations.last();
        if last.outcome is Passed { before.insert(last.unit) } else { before }
    }
}

pub open spec fn pass_count<U>(observations: Seq<Observation<U>>) -> nat
    decreases observations.len(),
{
    if observations.len() == 0 {
        0
    } else {
        pass_count(observations.drop_last()) + if observations.last().outcome is Passed { 1nat } else { 0 }
    }
}

pub open spec fn scoped_passes<U>(observations: Seq<Observation<U>>, candidates: Set<U>,
    good: spec_fn(U) -> bool,
) -> bool {
    forall|i: int| 0 <= i < observations.len() && (#[trigger] observations[i]).outcome is Passed
        ==> candidates.contains(observations[i].unit) && good(observations[i].unit)
}

pub proof fn campaign_passes_sound<U>(observations: Seq<Observation<U>>, candidates: Set<U>,
    good: spec_fn(U) -> bool,
)
    requires scoped_passes(observations, candidates, good),
    ensures distinct_passes(observations).subset_of(good_units(candidates, good)),
        distinct_passes(observations).len() <= pass_count(observations),
        pass_count(observations) <= observations.len(),
        forall|u: U| #[trigger] distinct_passes(observations).contains(u) <==> exists|i: int|
            0 <= i < observations.len() && (#[trigger] observations[i]).outcome is Passed
                && observations[i].unit == u,
    decreases observations.len(),
{
    broadcast use lemma_set_empty_len;
    if observations.len() > 0 {
        let prev = observations.drop_last();
        let last = observations.last();
        let prior = distinct_passes(prev);
        let current = distinct_passes(observations);
        assert forall|i: int| 0 <= i < prev.len() && (#[trigger] prev[i]).outcome is Passed
            implies candidates.contains(prev[i].unit) && good(prev[i].unit) by {
            assert(prev[i] == observations[i]);
        }
        campaign_passes_sound(prev, candidates, good);
        assert(last == observations[observations.len() - 1]);
        if last.outcome is Passed {
            assert(candidates.contains(last.unit) && good(last.unit));
            assert(current =~= prior.insert(last.unit));
            lemma_set_insert_len(prior, last.unit);
        }
        assert forall|u: U| #[trigger] current.contains(u) <==> exists|i: int|
            0 <= i < observations.len() && (#[trigger] observations[i]).outcome is Passed
                && observations[i].unit == u by {
            if current.contains(u) {
                if prior.contains(u) {
                    let i = choose|i: int| 0 <= i < prev.len()
                        && prev[i].outcome is Passed && prev[i].unit == u;
                    assert(prev[i] == observations[i]);
                } else {
                    assert(last.outcome is Passed && last.unit == u);
                }
            }
            if exists|i: int| 0 <= i < observations.len() && observations[i].outcome is Passed
                && observations[i].unit == u {
                let i = choose|i: int| 0 <= i < observations.len()
                    && observations[i].outcome is Passed && observations[i].unit == u;
                if i < prev.len() {
                    assert(prev[i] == observations[i]);
                    assert(prior.contains(u));
                } else {
                    assert(i == observations.len() - 1);
                }
            }
        }
    }
}

pub open spec fn passing_units_distinct<U>(observations: Seq<Observation<U>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < observations.len()
        && (#[trigger] observations[i]).outcome is Passed
        && (#[trigger] observations[j]).outcome is Passed
        ==> observations[i].unit != observations[j].unit
}

pub proof fn count_distinct_observations<U>(observations: Seq<Observation<U>>, candidates: Set<U>,
    good: spec_fn(U) -> bool,
)
    requires scoped_passes(observations, candidates, good), passing_units_distinct(observations),
    ensures distinct_passes(observations).len() == pass_count(observations),
    decreases observations.len(),
{
    broadcast use lemma_set_empty_len;
    if observations.len() > 0 {
        let prev = observations.drop_last();
        let last = observations.last();
        assert forall|i: int| 0 <= i < prev.len() && (#[trigger] prev[i]).outcome is Passed
            implies candidates.contains(prev[i].unit) && good(prev[i].unit) by {
            assert(prev[i] == observations[i]);
        }
        assert forall|i: int, j: int| 0 <= i < j < prev.len()
            && (#[trigger] prev[i]).outcome is Passed && (#[trigger] prev[j]).outcome is Passed
            implies prev[i].unit != prev[j].unit by {
            assert(prev[i] == observations[i] && prev[j] == observations[j]);
        }
        count_distinct_observations(prev, candidates, good);
        assert(last == observations[observations.len() - 1]);
        if last.outcome is Passed {
            campaign_passes_sound(prev, candidates, good);
            let prior = distinct_passes(prev);
            assert(!prior.contains(last.unit)) by {
                if prior.contains(last.unit) {
                    let i = choose|i: int| 0 <= i < prev.len() && prev[i].outcome is Passed
                        && prev[i].unit == last.unit;
                    assert(prev[i] == observations[i]);
                }
            }
            lemma_set_insert_len(prior, last.unit);
        }
    }
}

pub open spec fn all_pass<U>(observations: Seq<Observation<U>>) -> bool {
    forall|i: int| 0 <= i < observations.len() ==> (#[trigger] observations[i]).outcome is Passed
}

pub proof fn all_pass_count<U>(observations: Seq<Observation<U>>)
    requires all_pass(observations),
    ensures pass_count(observations) == observations.len(),
    decreases observations.len(),
{
    if observations.len() > 0 {
        let prev = observations.drop_last();
        assert forall|i: int| 0 <= i < prev.len() implies (#[trigger] prev[i]).outcome is Passed by {
            assert(prev[i] == observations[i]);
        }
        all_pass_count(prev);
        assert(observations.last() == observations[observations.len() - 1]);
    }
}

pub open spec fn bad_upper<U>(original: Set<U>, known_good: Set<U>, credited: Set<U>) -> nat {
    original.difference(known_good + credited).len()
}

pub proof fn deterministic_bound<U>(original: Set<U>, known_good: Set<U>, known_bad: Set<U>,
    credited: Set<U>, good: spec_fn(U) -> bool, budget: nat,
)
    requires sound_census(original, known_good, known_bad, good),
        credited.subset_of(good_units(residual(original, known_good, known_bad), good)),
    ensures known_good.disjoint(known_bad),
        known_good.disjoint(credited) && known_bad.disjoint(credited),
        original.len() == known_good.len() + known_bad.len() + residual(original, known_good, known_bad).len(),
        original.len() == known_good.len() + credited.len() + bad_upper(original, known_good, credited),
        known_bad.len() <= bad_units(original, good).len() <= bad_upper(original, known_good, credited),
        known_bad.len() > budget ==> bad_units(original, good).len() > budget,
        bad_upper(original, known_good, credited) <= budget ==> bad_units(original, good).len() <= budget,
{
    let certified = known_good + known_bad;
    let candidates = residual(original, known_good, known_bad);
    let confirmed = known_good + credited;
    let unconfirmed = original.difference(confirmed);
    let bad = bad_units(original, good);
    assert(certified + candidates =~= original);
    assert(certified.disjoint(candidates));
    assert(known_good.disjoint(known_bad));
    lemma_set_disjoint_lens(known_good, known_bad);
    lemma_set_disjoint_lens(certified, candidates);
    assert(confirmed + unconfirmed =~= original);
    assert(confirmed.disjoint(unconfirmed));
    assert(known_good.disjoint(credited));
    assert(known_bad.disjoint(credited));
    lemma_set_disjoint_lens(known_good, credited);
    lemma_set_disjoint_lens(confirmed, unconfirmed);
    assert(bad.subset_of(unconfirmed));
    lemma_len_subset(bad, unconfirmed);
    lemma_len_subset(known_bad, bad);
}

pub proof fn partial_campaign_bound<U>(original: Set<U>, known_good: Set<U>, known_bad: Set<U>,
    observations: Seq<Observation<U>>, good: spec_fn(U) -> bool, budget: nat,
)
    requires sound_census(original, known_good, known_bad, good),
        scoped_passes(observations, residual(original, known_good, known_bad), good),
    ensures ({
        let passes = distinct_passes(observations);
        let upper = bad_upper(original, known_good, passes);
        &&& known_good.disjoint(passes) && known_bad.disjoint(passes)
        &&& passes.len() <= pass_count(observations)
        &&& upper == (original.len() - known_good.len() - passes.len()) as nat
        &&& known_bad.len() <= bad_units(original, good).len() <= upper
        &&& known_bad.len() > budget ==> bad_units(original, good).len() > budget
        &&& upper <= budget ==> bad_units(original, good).len() <= budget
    }),
{
    campaign_passes_sound(observations, residual(original, known_good, known_bad), good);
    deterministic_bound(original, known_good, known_bad, distinct_passes(observations), good, budget);
}

pub proof fn zero_risk_all_pass<U>(original: Set<U>, known_good: Set<U>, known_bad: Set<U>,
    observations: Seq<Observation<U>>, good: spec_fn(U) -> bool, budget: nat,
)
    requires sound_census(original, known_good, known_bad, good),
        scoped_passes(observations, residual(original, known_good, known_bad), good),
        passing_units_distinct(observations), all_pass(observations),
        known_bad.len() <= budget < known_bad.len() + residual(original, known_good, known_bad).len(),
        observations.len() == ((residual(original, known_good, known_bad).len()
            - (budget + 1 - known_bad.len())) as nat) + 1,
    ensures distinct_passes(observations).len() == observations.len(),
        bad_upper(original, known_good, distinct_passes(observations)) == budget,
        bad_units(original, good).len() <= budget,
{
    let candidates = residual(original, known_good, known_bad);
    let credited = distinct_passes(observations);
    let threshold = (budget + 1 - known_bad.len()) as nat;
    assert(1 <= threshold <= candidates.len());
    campaign_passes_sound(observations, candidates, good);
    count_distinct_observations(observations, candidates, good);
    all_pass_count(observations);
    deterministic_bound(original, known_good, known_bad, credited, good, budget);
}

pub open spec fn row_credit<U, R>(candidates: Set<U>, row: spec_fn(U) -> R, replayed: Set<R>) -> Set<U> {
    candidates.filter(|u: U| replayed.contains(row(u)))
}

pub open spec fn extra_row_credit<U>(observed: Set<U>, rows: Set<U>) -> Set<U> {
    rows.difference(observed)
}

pub proof fn nonoverlapping_row_gain<U>(observed: Set<U>, rows: Set<U>)
    ensures observed.disjoint(extra_row_credit(observed, rows)),
        observed + rows =~= observed + extra_row_credit(observed, rows),
        (observed + rows).len() == observed.len() + extra_row_credit(observed, rows).len(),
{
    let added = extra_row_credit(observed, rows);
    assert(observed.disjoint(added));
    assert(observed + rows =~= observed + added);
    lemma_set_disjoint_lens(observed, added);
}

pub proof fn partial_and_row_bound<U, R>(original: Set<U>, known_good: Set<U>, known_bad: Set<U>,
    observations: Seq<Observation<U>>, row: spec_fn(U) -> R, replayed: Set<R>,
    good: spec_fn(U) -> bool, budget: nat,
)
    requires sound_census(original, known_good, known_bad, good),
        scoped_passes(observations, residual(original, known_good, known_bad), good),
        forall|u: U| residual(original, known_good, known_bad).contains(u) && #[trigger] replayed.contains(row(u))
            ==> good(u),
    ensures ({
        let seen = distinct_passes(observations);
        let rows = row_credit(residual(original, known_good, known_bad), row, replayed);
        let extra = extra_row_credit(seen, rows);
        let upper = bad_upper(original, known_good, seen + rows);
        &&& seen.disjoint(extra)
        &&& (seen + rows).len() == seen.len() + extra.len()
        &&& upper == (original.len() - known_good.len() - seen.len() - extra.len()) as nat
        &&& bad_upper(original, known_good, seen) == upper + extra.len()
        &&& known_bad.len() <= bad_units(original, good).len() <= upper
        &&& upper <= budget ==> bad_units(original, good).len() <= budget
    }),
{
    let candidates = residual(original, known_good, known_bad);
    let seen = distinct_passes(observations);
    let rows = row_credit(candidates, row, replayed);
    campaign_passes_sound(observations, candidates, good);
    assert forall|u: U| #[trigger] rows.contains(u) implies good_units(candidates, good).contains(u) by {
        assert(replayed.contains(row(u)));
    }
    nonoverlapping_row_gain(seen, rows);
    assert((seen + rows).subset_of(good_units(candidates, good)));
    deterministic_bound(original, known_good, known_bad, seen, good, budget);
    deterministic_bound(original, known_good, known_bad, seen + rows, good, budget);
}

}
