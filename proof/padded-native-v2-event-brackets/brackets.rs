//! Feasible stopped states of two ordered client events with bracketed times.
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub struct Windows {
    pub prompt_min: u64,
    pub prompt_max: u64,
    pub receipt_min: u64,
    pub receipt_max: u64,
}

#[derive(Clone, Copy)]
pub enum Prefix { BeforePrompt, BeforeReceipt, Completed }

pub open spec fn valid(w: Windows) -> bool {
    &&& w.prompt_min <= w.prompt_max
    &&& w.receipt_min <= w.receipt_max
    &&& w.prompt_min <= w.receipt_max
}

pub open spec fn feasible(w: Windows, p: u64, r: u64) -> bool {
    w.prompt_min <= p <= w.prompt_max && w.receipt_min <= r <= w.receipt_max && p <= r
}

pub open spec fn prefix(p: u64, r: u64, t: u64) -> Prefix {
    if t < p { Prefix::BeforePrompt }
    else if t < r { Prefix::BeforeReceipt }
    else { Prefix::Completed }
}

pub open spec fn possible(w: Windows, t: u64, k: Prefix) -> bool {
    match k {
        Prefix::BeforePrompt => t < w.prompt_max && t < w.receipt_max,
        Prefix::BeforeReceipt => w.prompt_min <= t < w.receipt_max,
        Prefix::Completed => w.prompt_min <= t && w.receipt_min <= t,
    }
}

pub fn permits(w: Windows, t: u64, k: Prefix) -> (out: bool)
    ensures out == possible(w, t, k),
{
    match k {
        Prefix::BeforePrompt => t < w.prompt_max && t < w.receipt_max,
        Prefix::BeforeReceipt => w.prompt_min <= t && t < w.receipt_max,
        Prefix::Completed => w.prompt_min <= t && w.receipt_min <= t,
    }
}

pub proof fn sound(w: Windows, t: u64, p: u64, r: u64)
    requires feasible(w, p, r),
    ensures possible(w, t, prefix(p, r, t)),
{}

pub proof fn witness(w: Windows, t: u64, k: Prefix) -> (pair: (u64, u64))
    requires valid(w), possible(w, t, k),
    ensures feasible(w, pair.0, pair.1), prefix(pair.0, pair.1, t) == k,
{
    match k {
        Prefix::BeforePrompt => {
            let p = if w.prompt_max <= w.receipt_max { w.prompt_max } else { w.receipt_max };
            (p, w.receipt_max)
        },
        Prefix::BeforeReceipt => (w.prompt_min, w.receipt_max),
        Prefix::Completed => {
            let r = if w.receipt_min >= w.prompt_min { w.receipt_min } else { w.prompt_min };
            (w.prompt_min, r)
        },
    }
}

// Each row carries its original weight and the test selected at its public view.
// The three votes need not be monotone in the amount of progress.
pub struct Trial {
    pub window: Windows,
    pub deadline: u64,
    pub weight: nat,
    pub before_prompt: bool,
    pub before_receipt: bool,
    pub completed: bool,
}

pub open spec fn accepts(row: Trial, phase: Prefix) -> bool {
    match phase {
        Prefix::BeforePrompt => row.before_prompt,
        Prefix::BeforeReceipt => row.before_receipt,
        Prefix::Completed => row.completed,
    }
}

pub open spec fn has_vote(row: Trial, answer: bool) -> bool {
    exists |p: Prefix| #[trigger] accepts(row, p) == answer && possible(row.window, row.deadline, p)
}

pub open spec fn vote(row: Trial, times: (u64, u64)) -> bool {
    accepts(row, prefix(times.0, times.1, row.deadline))
}

pub open spec fn extrema(rows: Seq<Trial>, upper: bool) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        let row = rows.last();
        let accept = if upper { has_vote(row, true) } else { !has_vote(row, false) };
        extrema(rows.drop_last(), upper) + if accept { row.weight } else { 0 }
    }
}

pub open spec fn count(rows: Seq<Trial>, times: Seq<(u64, u64)>) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        count(rows.drop_last(), times.drop_last())
        + if vote(rows.last(), times.last()) { rows.last().weight } else { 0 }
    }
}

pub open spec fn matches(rows: Seq<Trial>, times: Seq<(u64, u64)>) -> bool {
    &&& rows.len() == times.len()
    &&& forall|i: int| 0 <= i < rows.len() ==>
        feasible(#[trigger] rows[i].window, times[i].0, times[i].1)
}

pub proof fn bound(rows: Seq<Trial>, times: Seq<(u64, u64)>)
    requires matches(rows, times),
    ensures extrema(rows, false) <= count(rows, times) <= extrema(rows, true),
    decreases rows.len(),
{
    if rows.len() != 0 {
        let r = rows.drop_last();
        let t = times.drop_last();
        assert forall|i: int| 0 <= i < r.len() implies
            feasible(#[trigger] r[i].window, t[i].0, t[i].1) by {
            assert(r[i] == rows[i] && t[i] == times[i]);
        }
        bound(r, t);
        let i = rows.len() - 1;
        assert(rows.last() == rows[i] && times.last() == times[i]);
        let row = rows.last();
        let (p, r) = times.last();
        sound(row.window, row.deadline, p, r);
        let k = prefix(p, r, row.deadline);
        assert(has_vote(row, accepts(row, k)));
    }
}

proof fn calibration(row: Trial, preferred: bool) -> (out: (u64, u64))
    requires valid(row.window),
    ensures feasible(row.window, out.0, out.1),
        vote(row, out) == (if has_vote(row, preferred) { preferred } else { !preferred }),
{
    if has_vote(row, preferred) {
        let k = choose|k: Prefix| #[trigger] accepts(row, k) == preferred
            && possible(row.window, row.deadline, k);
        witness(row.window, row.deadline, k)
    } else {
        let p = row.window.prompt_min;
        let r = row.window.receipt_max;
        sound(row.window, row.deadline, p, r);
        let k = prefix(p, r, row.deadline);
        assert(has_vote(row, accepts(row, k)));
        (p, r)
    }
}

pub proof fn attain(rows: Seq<Trial>, upper: bool) -> (times: Seq<(u64, u64)>)
    requires forall|i: int| 0 <= i < rows.len() ==> valid(#[trigger] rows[i].window),
    ensures matches(rows, times), count(rows, times) == extrema(rows, upper),
    decreases rows.len(),
{
    if rows.len() == 0 {
        seq![]
    } else {
        let p = rows.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies valid(#[trigger] p[i].window) by {
            assert(p[i] == rows[i]);
        }
        let prior = attain(p, upper);
        let row = rows.last();
        assert(rows[rows.len() - 1] == row);
        let last = calibration(row, upper);
        let result = prior.push(last);
        assert(result.drop_last() =~= prior);
        assert(result.last() == last);
        assert forall|i: int| 0 <= i < rows.len() implies
            feasible(#[trigger] rows[i].window, result[i].0, result[i].1) by {
            if i < p.len() {
                assert(p[i] == rows[i] && prior[i] == result[i]);
            } else {
                assert(rows[i] == row && result[i] == last);
            }
        }
        result
    }
}

} // verus!
