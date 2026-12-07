//! Predict the completion of one addressed local receipt writer at bounded polls.
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Evidence { Pending, Unknown, Complete }

pub struct Predictor {
    // Zero skips all ambiguous polls. Positive tickets count down on ambiguity.
    pub ticket: u64,
    pub complete: bool,
}

pub open spec fn next_ticket(ticket: nat, view: Evidence) -> nat {
    if view == Evidence::Unknown && ticket > 0 { (ticket-1) as nat } else { ticket }
}

pub open spec fn step(done: bool, ticket: nat, view: Evidence) -> bool {
    done || view == Evidence::Complete || (view == Evidence::Unknown && ticket == 1)
}

impl Predictor {
    pub fn poll(&mut self, view: Evidence) -> (first_completion: bool)
        ensures final(self).complete == step(old(self).complete,old(self).ticket as nat,view),
                first_completion == (!old(self).complete && final(self).complete),
                final(self).ticket == next_ticket(old(self).ticket as nat,view),
    {
        let previous = self.complete;
        match view {
            Evidence::Complete => self.complete = true,
            Evidence::Unknown if self.ticket > 0 => {
                if self.ticket == 1 { self.complete = true; }
                self.ticket -= 1;
            },
            _ => {},
        }
        !previous && self.complete
    }
}

pub struct Cut { pub view: Evidence, pub actual: bool }

pub open spec fn covered(previous: bool, cuts: Seq<Cut>) -> bool
    decreases cuts.len(),
{
    cuts.len() == 0 || {
        let cut = cuts[0];
        &&& (previous ==> cut.actual)
        &&& (cut.view == Evidence::Pending ==> !cut.actual)
        &&& (cut.view == Evidence::Complete ==> cut.actual)
        &&& covered(cut.actual,cuts.drop_first())
    }
}

pub open spec fn agrees(done: bool,ticket: nat,cuts: Seq<Cut>) -> bool
    decreases cuts.len(),
{
    cuts.len() == 0 || {
        let cut = cuts[0];
        let predicted = step(done,ticket,cut.view);
        predicted == cut.actual &&
            agrees(predicted,next_ticket(ticket,cut.view),cuts.drop_first())
    }
}

pub open spec fn ambiguous(cuts: Seq<Cut>) -> nat
    decreases cuts.len(),
{
    if cuts.len() == 0 { 0 } else {
        ambiguous(cuts.drop_first()) + (if cuts[0].view == Evidence::Unknown { 1nat } else { 0nat })
    }
}

// The witness is only for counting matching initial tickets. The executable
// predictor receives a ticket before the first poll and sees only its view.
pub proof fn matching_ticket(done: bool,cuts: Seq<Cut>) -> (ticket: nat)
    requires covered(done,cuts),
    ensures ticket <= ambiguous(cuts), agrees(done,ticket,cuts),
    decreases cuts.len(),
{
    if cuts.len() == 0 { return 0; }
    let cut = cuts[0];
    let tail = cuts.drop_first();
    let later = matching_ticket(cut.actual,tail);
    if cut.view != Evidence::Unknown { return later; }
    if done || !cut.actual {
        if later == 0 { return 0; }
        return later+1;
    }
    stays_complete(0,tail);
    1
}

proof fn stays_complete(ticket: nat,cuts: Seq<Cut>)
    requires covered(true,cuts),
    ensures agrees(true,ticket,cuts),
    decreases cuts.len(),
{
    if cuts.len() > 0 { stays_complete(next_ticket(ticket,cuts[0].view),cuts.drop_first()); }
}

// With tapes and other observations fixed, the environment can choose a
// new observation or stop using all previous completion answers. Only the
// reference uses the hidden state. The predictor calls the public rule on
// its OWN history, including after a wrong guess.
pub type Policy = spec_fn(Seq<bool>) -> Option<Evidence>;
pub type Truth = spec_fn(Seq<bool>) -> bool;

pub open spec fn reference(policy: Policy,truth: Truth,h: Seq<bool>,fuel: nat) -> Seq<Cut>
    decreases fuel,
{
    if fuel == 0 { Seq::empty() } else {
        match policy(h) {
            None => Seq::empty(),
            Some(view) => {
                let actual = truth(h);
                seq![Cut { view, actual }] +
                    reference(policy,truth,h.push(actual),(fuel-1) as nat)
            },
        }
    }
}

pub open spec fn predicted(policy: Policy,h: Seq<bool>,fuel: nat,done: bool,ticket: nat) -> Seq<bool>
    decreases fuel,
{
    if fuel == 0 { Seq::empty() } else {
        match policy(h) {
            None => Seq::empty(),
            Some(view) => {
                let answer = step(done,ticket,view);
                seq![answer] + predicted(policy,h.push(answer),(fuel-1) as nat,
                                         answer,next_ticket(ticket,view))
            },
        }
    }
}

pub proof fn same_adaptive_history(policy: Policy,truth: Truth,h: Seq<bool>,
                                    fuel: nat,done: bool,ticket: nat)
    requires agrees(done,ticket,reference(policy,truth,h,fuel)),
    ensures predicted(policy,h,fuel,done,ticket) ==
        reference(policy,truth,h,fuel).map(|i:int,cut: Cut| cut.actual),
    decreases fuel,
{
    if fuel > 0 {
        if let Some(view) = policy(h) {
            let answer = truth(h);
            let tail = reference(policy,truth,h.push(answer),(fuel-1) as nat);
            let cuts = reference(policy,truth,h,fuel);
            assert(cuts.drop_first() =~= tail);
            assert(cuts[0].actual == answer && cuts[0].view == view);
            same_adaptive_history(policy,truth,h.push(answer),(fuel-1) as nat,
                                  answer,next_ticket(ticket,view));
            assert(cuts.map(|i:int,c: Cut| c.actual) =~=
                   seq![answer] + tail.map(|i:int,c: Cut| c.actual));
        }
    }
}

// Count the uniform initial tickets for a fixed reference execution. A
// stopped run of zero polls and a run that never delivers are included.
pub open spec fn matches_through(limit: nat,cuts: Seq<Cut>) -> nat
    decreases limit,
{
    (if agrees(false,limit,cuts) { 1nat } else { 0nat }) +
    (if limit == 0 { 0nat } else { matches_through((limit-1) as nat,cuts) })
}

proof fn count_witness(limit: nat,ticket: nat,cuts: Seq<Cut>)
    requires ticket <= limit, agrees(false,ticket,cuts),
    ensures 1 <= matches_through(limit,cuts),
    decreases limit,
{
    if ticket < limit { count_witness((limit-1) as nat,ticket,cuts); }
}

pub struct Run { pub cuts: Seq<Cut>, pub weight: nat }

pub open spec fn mass(runs: Seq<Run>) -> nat
    decreases runs.len(),
{
    if runs.len() == 0 { 0 } else { runs[0].weight + mass(runs.drop_first()) }
}

pub open spec fn matching_mass(limit: nat,runs: Seq<Run>) -> nat
    decreases runs.len(),
{
    if runs.len() == 0 { 0 } else {
        runs[0].weight * matches_through(limit,runs[0].cuts) + matching_mass(limit,runs.drop_first())
    }
}

pub proof fn weighted_floor(limit: nat,runs: Seq<Run>)
    requires forall|i:int| 0 <= i < runs.len() ==>
             covered(false,#[trigger] runs[i].cuts) && ambiguous(runs[i].cuts) <= limit,
    ensures matching_mass(limit,runs) >= mass(runs),
    decreases runs.len(),
{
    if runs.len() > 0 {
        let row = runs[0];
        let witness = matching_ticket(false,row.cuts);
        count_witness(limit,witness,row.cuts);
        assert(row.weight * matches_through(limit,row.cuts) >= row.weight) by(nonlinear_arith)
            requires matches_through(limit,row.cuts) >= 1;
        let tail = runs.drop_first();
        assert forall|i:int| 0 <= i < tail.len() implies
            covered(false,#[trigger] tail[i].cuts) && ambiguous(tail[i].cuts) <= limit by {
            assert(tail[i] == runs[i+1]);
        }
        weighted_floor(limit,tail);
    }
}

// Minimax control: if every one of B polls is ambiguous, B+1 different
// completion histories fit the same public observations. Fix any predictor
// tape (even one producing non-monotone answers). Its one answer string can
// match at most one of these histories.
pub open spec fn crossing(polls: nat,first: nat) -> Seq<bool> {
    Seq::new(polls, |i:int| i >= first)
}

pub open spec fn matching_crossings(polls: nat,last: nat,answers: Seq<bool>) -> nat
    decreases last,
{
    (if answers == crossing(polls,last) { 1nat } else { 0nat }) +
    (if last == 0 { 0nat } else { matching_crossings(polls,(last-1) as nat,answers) })
}

proof fn no_earlier_match(polls: nat,last: nat,first: nat)
    requires last < first <= polls,
    ensures matching_crossings(polls,last,crossing(polls,first)) == 0,
    decreases last,
{
    assert(crossing(polls,last)[last as int] && !crossing(polls,first)[last as int]);
    if last > 0 { no_earlier_match(polls,(last-1) as nat,first); }
}

pub proof fn at_most_one(polls: nat,last: nat,answers: Seq<bool>)
    requires last <= polls,
    ensures matching_crossings(polls,last,answers) <= 1,
    decreases last,
{
    if last > 0 {
        if answers == crossing(polls,last) {
            no_earlier_match(polls,(last-1) as nat,last);
        } else {
            at_most_one(polls,(last-1) as nat,answers);
        }
    }
}

}
