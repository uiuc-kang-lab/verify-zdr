//! Finite weighted advantage at a stopping rule on the actual receipt histories.
//! A missing next return leaves the continuation of that arm unconstrained.
use vstd::prelude::*;
use super::general_receipt_observer::{Trace, V2Arm, OriginalArm, Stop, First, End};
#[cfg(verus_keep_ghost)]
use super::general_receipt_observer::{compatible, exact, finished, first_difference, unique_first, stopped_test};
#[cfg(verus_keep_ghost)]
use joint_environment::pushforward;

verus! {
pub type Population<X> = Seq<(X, nat)>;
pub ghost struct Arm<A> {
    pub trace: Trace<A>, pub budget: nat, pub stop: Stop, pub test: Stop,
    pub after_missing: bool,
}
pub ghost struct Trial {
    pub v2: Trace<V2Arm>, pub original: Trace<OriginalArm>, pub budget: nat,
    pub stop: Stop, pub test: Stop, pub missing_v2: bool, pub missing_original: bool,
}
impl Trial {
    pub open spec fn left(self) -> Arm<V2Arm> {
        Arm { trace: self.v2, budget: self.budget, stop: self.stop, test: self.test, after_missing: self.missing_v2 }
    }
    pub open spec fn right(self) -> Arm<OriginalArm> {
        Arm { trace: self.original, budget: self.budget, stop: self.stop, test: self.test, after_missing: self.missing_original }
    }
    pub open spec fn first(self) -> First {
        choose|f: First| exact(self.v2, self.original, self.budget, self.stop, f)
    }
}
impl<A> Arm<A> {
    pub open spec fn terminal(self) -> Option<nat> {
        if exists|k: nat| finished(self.trace, self.budget, self.stop, k) {
            Some(choose|k: nat| finished(self.trace, self.budget, self.stop, k))
        } else { None }
    }
    pub open spec fn accepts(self) -> bool {
        match self.terminal() {
            Some(k) => (self.test)(self.trace.history().take(k as int)),
            None => self.after_missing,
        }
    }
}

pub enum Charge { None, Public, Private, Missing }
pub open spec fn charge(t: Trial) -> Charge {
    match t.first().end {
        End::Public => Charge::Public,
        End::Private => Charge::Private,
        End::MissingBoth | End::MissingV2 | End::MissingOriginal => Charge::Missing,
        _ => Charge::None,
    }
}

/// Either arm's unobserved continuation may choose either bit. When both reached
/// their stopping rule, every charged difference is an actual returned round.
pub proof fn classify(t: Trial)
    requires compatible(t.v2, t.original),
    ensures exact(t.v2, t.original, t.budget, t.stop, t.first()),
        charge(t) == Charge::None ==> t.left().accepts() == t.right().accepts(),
        charge(t) == Charge::Public ==> t.v2.rows()[t.first().index as int].window != t.original.rows()[t.first().index as int].window,
        t.left().terminal().is_some() && t.right().terminal().is_some() ==> charge(t) != Charge::Missing,
{
    let witness = first_difference(t.v2, t.original, t.budget, t.stop);
    let f = t.first();
    assert(exact(t.v2, t.original, t.budget, t.stop, f));
    unique_first(t.v2, t.original, t.budget, t.stop, f, witness);
    if f.end is Public { super::general_receipt_observer::public_window(t.v2, t.original, t.budget, t.stop, f); }
    let a = t.v2.history();
    let b = t.original.history();
    let k = f.index as int;
    if charge(t) == Charge::None {
        assert(finished(t.v2, t.budget, t.stop, f.index));
        assert forall|i: int| 0 <= i < k implies
            super::general_receipt_observer::ready(t.original.environment(), t.stop, #[trigger] b.take(i), t.budget) by {
            assert(a.take(i) =~= a.take(k).take(i));
            assert(b.take(i) =~= b.take(k).take(i));
        }
        assert(finished(t.original, t.budget, t.stop, f.index));
        assert(exists|i: nat| finished(t.left().trace, t.left().budget, t.left().stop, i)) by {
            assert(finished(t.left().trace, t.left().budget, t.left().stop, f.index));
        }
        assert(exists|i: nat| finished(t.right().trace, t.right().budget, t.right().stop, i)) by {
            assert(finished(t.right().trace, t.right().budget, t.right().stop, f.index));
        }
        assert(t.left().terminal().is_some() && t.right().terminal().is_some());
    }
    if let (Some(l), Some(r)) = (t.left().terminal(), t.right().terminal()) {
        let result = stopped_test(t.v2, t.original, t.budget, t.stop, t.test, l, r);
        unique_first(t.v2, t.original, t.budget, t.stop, result, f);
    }
}

pub open spec fn mass<X>(rows: Population<X>, test: spec_fn(X) -> bool) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        mass(rows.drop_last(), test) + if test(rows.last().0) { rows.last().1 } else { 0nat }
    }
}

proof fn project_mass<X,Y>(rows: Population<X>, proj: spec_fn(X) -> Y, test: spec_fn(Y) -> bool)
    ensures mass(pushforward(rows, proj), test) == mass(rows, |x: X| test(proj(x))),
    decreases rows.len(),
{
    if rows.len() > 0 {
        project_mass(rows.drop_last(), proj, test);
        assert(pushforward(rows, proj).drop_last() =~= pushforward(rows.drop_last(), proj));
    }
}

pub open spec fn valid(rows: Population<Trial>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> compatible((#[trigger] rows[i]).0.v2, rows[i].0.original)
}
pub open spec fn charged(rows: Population<Trial>, c: Charge) -> nat {
    mass(rows, |p: Trial| charge(p) == c)
}

proof fn sum_trials(rows: Population<Trial>)
    requires valid(rows),
    ensures ({
        let x = mass(rows, |p: Trial| p.left().accepts());
        let y = mass(rows, |p: Trial| p.right().accepts());
        let loss = charged(rows, Charge::Public) + charged(rows, Charge::Private) + charged(rows, Charge::Missing);
        &&& x <= y + loss && y <= x + loss
        &&& loss + charged(rows, Charge::None) == mass(rows, |_: Trial| true)
    }),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        assert forall|i: int| 0 <= i < prior.len() implies
            compatible((#[trigger] prior[i]).0.v2, prior[i].0.original) by { assert(prior[i] == rows[i]); }
        sum_trials(prior);
        let t = rows.last().0;
        classify(t);
        match charge(t) { Charge::None => {}, Charge::Public => {}, Charge::Private => {}, Charge::Missing => {} }
    }
}

/// Project the same finite population to separately stopped trials. Each column's
/// test sees its own terminal public and private history, using the common budget
/// and stopping rule. Dividing by their common positive mass gives probabilities.
pub proof fn stopped_advantage(rows: Population<Trial>)
    requires valid(rows),
    ensures ({
        let left = pushforward(rows, |p: Trial| p.left());
        let right = pushforward(rows, |p: Trial| p.right());
        let x = mass(left, |a: Arm<V2Arm>| a.accepts());
        let y = mass(right, |a: Arm<OriginalArm>| a.accepts());
        let total = mass(rows, |_: Trial| true);
        let loss = charged(rows, Charge::Public) + charged(rows, Charge::Private) + charged(rows, Charge::Missing);
        &&& x <= y + loss && y <= x + loss && loss <= total
        &&& mass(left, |_: Arm<V2Arm>| true) == total && mass(right, |_: Arm<OriginalArm>| true) == total
    }),
{
    sum_trials(rows);
    let lp = |p: Trial| p.left();
    let rp = |p: Trial| p.right();
    let lt = |a: Arm<V2Arm>| a.accepts();
    let rt = |a: Arm<OriginalArm>| a.accepts();
    let all_l = |_: Arm<V2Arm>| true;
    let all_r = |_: Arm<OriginalArm>| true;
    assert((|p: Trial| lt(lp(p))) =~= (|p: Trial| p.left().accepts()));
    assert((|p: Trial| rt(rp(p))) =~= (|p: Trial| p.right().accepts()));
    assert((|p: Trial| all_l(lp(p))) =~= (|_: Trial| true));
    assert((|p: Trial| all_r(rp(p))) =~= (|_: Trial| true));
    project_mass(rows, lp, lt);
    project_mass(rows, rp, rt);
    project_mass(rows, lp, all_l);
    project_mass(rows, rp, all_r);
}
}
