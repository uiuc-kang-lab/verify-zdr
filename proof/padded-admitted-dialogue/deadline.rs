// Exact cost of a common public response deadline, including censored runs.
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Clock { Before, Waiting(u64), Returned(u64) }

#[derive(Clone,Copy)]
pub enum Event { Other, RequestSent, ResponseRead(usize) }

impl Clock {
    // The host samples the same monotonic clock after these socket returns.
    // A different socket, a repeated request marker, EOF or a pending read
    // cannot produce or replace a measured delay.
    pub fn observe(&mut self, owner:usize, socket:usize, event:Event, sample:u64)
        requires match *old(self) { Clock::Waiting(t) => sample >= t, _ => true },
        ensures *final(self) == if owner != socket { *old(self) } else {
            match (*old(self), event) {
                (Clock::Before, Event::RequestSent) => Clock::Waiting(sample),
                (Clock::Waiting(t), Event::ResponseRead(n)) if n > 0 => Clock::Returned((sample-t) as u64),
                _ => *old(self),
            }
        },
    {
        if socket == owner {
            match (*self, event) {
                (Clock::Before, Event::RequestSent) => *self = Clock::Waiting(sample),
                (Clock::Waiting(t), Event::ResponseRead(n)) if n > 0 => *self = Clock::Returned(sample-t),
                _ => {},
            }
        }
    }

    pub fn vote(&self, d:u64) -> (v:bool)
        ensures v == match *self { Clock::Returned(t) => t <= d, _ => false },
    {
        match *self { Clock::Returned(t) => t <= d, _ => false }
    }
}

pub struct Row {
    pub weight: nat,
    // Local monotonic sample after the first positive response read, relative
    // to the sample after the last request send. None includes stopped runs.
    pub elapsed: Option<nat>,
}

pub open spec fn mass(rows: Seq<Row>) -> nat decreases rows.len() {
    if rows.len() == 0 { 0 } else { mass(rows.drop_last()) + rows.last().weight }
}

pub open spec fn votes(rows: Seq<Row>, deadline: nat) -> nat decreases rows.len() {
    if rows.len() == 0 { 0 } else {
        votes(rows.drop_last(), deadline) + match rows.last().elapsed {
            Some(t) if t <= deadline => rows.last().weight,
            _ => 0,
        }
    }
}

// Return the most recent sampled time at or before the deadline. Include zero
// so the empty prefix and a response at time zero are both handled.
pub open spec fn prior(rows: Seq<Row>, deadline: nat) -> nat decreases rows.len() {
    if rows.len() == 0 { 0 } else {
        let p = prior(rows.drop_last(), deadline);
        match rows.last().elapsed {
            Some(t) if p < t && t <= deadline => t,
            _ => p,
        }
    }
}

pub proof fn floor(rows: Seq<Row>, d: nat)
    ensures prior(rows,d) <= d,
        prior(rows,d) == 0 || exists|i:int| 0 <= i < rows.len()
            && (#[trigger] rows[i]).elapsed == Some(prior(rows,d)),
        forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).elapsed.is_some()
            && rows[i].elapsed.unwrap() <= d ==> rows[i].elapsed.unwrap() <= prior(rows,d),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let p = rows.drop_last();
        floor(p,d);
        assert forall|i:int| 0 <= i < p.len() implies #[trigger] p[i] == rows[i] by {}
        assert forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).elapsed.is_some()
            && rows[i].elapsed.unwrap() <= d implies rows[i].elapsed.unwrap() <= prior(rows,d) by {
            if i < p.len() {
                assert(p[i] == rows[i]);
            } else {
                assert(rows[i] == rows.last());
            }
        }
        if prior(rows,d) != prior(p,d) {
            assert(rows[rows.len()-1].elapsed == Some(prior(rows,d)));
        }
    }
}

pub proof fn unchanged(rows: Seq<Row>, from: nat, to: nat)
    requires from <= to,
        forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).elapsed.is_some()
            && rows[i].elapsed.unwrap() <= to ==> rows[i].elapsed.unwrap() <= from,
    ensures votes(rows,from) == votes(rows,to),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let p = rows.drop_last();
        assert forall|i:int| 0 <= i < p.len() implies #[trigger] p[i] == rows[i] by {}
        unchanged(p,from,to);
        assert(rows.last()==rows[rows.len()-1]);
    }
}

pub open spec fn score(source: Seq<Row>, ideal: Seq<Row>, d: nat) -> int {
    votes(source,d) * mass(ideal) - votes(ideal,d) * mass(source)
}

pub open spec fn cut(source: Seq<Row>, ideal: Seq<Row>, d: nat) -> nat {
    let a = prior(source,d);
    let b = prior(ideal,d);
    if a >= b { a } else { b }
}

proof fn same_votes_at_cut(source: Seq<Row>, ideal: Seq<Row>, d: nat)
    ensures ({
        let c = cut(source,ideal,d);
        &&& c <= d
        &&& votes(source,c) == votes(source,d)
        &&& votes(ideal,c) == votes(ideal,d)
        &&& c == 0 || (exists|i:int| 0 <= i < source.len() && (#[trigger] source[i]).elapsed == Some(c))
            || (exists|j:int| 0 <= j < ideal.len() && (#[trigger] ideal[j]).elapsed == Some(c))
    }),
{
    floor(source,d);
    floor(ideal,d);
    let c = cut(source,ideal,d);
    unchanged(source,c,d);
    unchanged(ideal,c,d);
}

// A single deadline is fixed for both arms. Every possible signed advantage
// occurs at zero or a returned time from one of the original populations.
pub proof fn candidate(source: Seq<Row>, ideal: Seq<Row>, d: nat)
    ensures ({
        let c = cut(source,ideal,d);
        &&& c <= d && score(source,ideal,c) == score(source,ideal,d)
        &&& c == 0 || (exists|i:int| 0 <= i < source.len() && (#[trigger] source[i]).elapsed == Some(c))
            || (exists|j:int| 0 <= j < ideal.len() && (#[trigger] ideal[j]).elapsed == Some(c))
    }),
{
    same_votes_at_cut(source,ideal,d);
}

pub proof fn constant_votes(rows: Seq<Row>, elapsed: Option<nat>, d: nat)
    requires forall|i:int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).elapsed == elapsed,
    ensures votes(rows,d) == if elapsed.is_some() && elapsed.unwrap() <= d { mass(rows) } else { 0 },
    decreases rows.len(),
{
    if rows.len() > 0 {
        let p = rows.drop_last();
        assert forall|i:int| 0 <= i < p.len() implies #[trigger] p[i] == rows[i] by {}
        constant_votes(p,elapsed,d);
        assert(rows.last() == rows[rows.len()-1]);
    }
}

// A deterministic elapsed time (including a deterministic stall) produces a
// single vote. Its absolute normalized gap is at least the smaller source mass
// divided by total source mass, regardless of the two population sizes.
pub proof fn deterministic_cut(source: Seq<Row>, ideal: Seq<Row>, d: nat, elapsed: Option<nat>)
    requires forall|i:int| 0 <= i < ideal.len() ==> (#[trigger] ideal[i]).elapsed == elapsed,
    ensures ({
        let m = mass(source) as int;
        let v = votes(source,d) as int;
        let diff = score(source,ideal,d);
        let minority = if v <= m-v { v } else { m-v };
        (if diff >= 0 { diff } else { -diff }) >= minority * mass(ideal)
    }),
{
    constant_votes(ideal,elapsed,d);
    let m = mass(source) as int;
    let v = votes(source,d) as int;
    let w = mass(ideal) as int;
    let k = if v <= m-v { v } else { m-v };
    if elapsed.is_some() && elapsed.unwrap() <= d {
        assert(w*m == m*w) by(nonlinear_arith);
        assert(score(source,ideal,d) == v*w - m*w);
    } else {
        assert(score(source,ideal,d) == v*w);
    }
    assert(k*w <= v*w && k*w <= (m-v)*w && (m-v)*w == m*w-v*w)
        by(nonlinear_arith) requires k<=v, k<=m-v, w>=0;
}

// Each position represents one class of the permitted public input at the cut
// where the observer chooses a deadline. Include every weighted trial in its
// arm's class, even when it stops without obtaining a positive read.
pub struct View {
    pub source: Seq<Row>,
    pub ideal: Seq<Row>,
}

pub open spec fn total(views: Seq<View>, source: bool) -> nat decreases views.len() {
    if views.len() == 0 { 0 } else {
        total(views.drop_last(), source)
        + mass(if source { views.last().source } else { views.last().ideal })
    }
}

// Orientation permits the same scan to maximize either signed gap. Use the
// whole arm's mass, including views which occur in only the other arm.
pub open spec fn view_score(view: View, d: nat, real_mass: nat, ideal_mass: nat, reverse: bool) -> int {
    let gap = votes(view.source,d) * ideal_mass - votes(view.ideal,d) * real_mass;
    if reverse { -gap } else { gap }
}

spec fn best(view: View, real_mass: nat, ideal_mass: nat, reverse: bool, rows: Seq<Row>, start: nat)
    -> nat
    decreases rows.len(),
{
    if rows.len() == 0 {
        start
    } else {
        let old = best(view,real_mass,ideal_mass,reverse,rows.drop_last(),start);
        match rows.last().elapsed {
            Some(new) if view_score(view,new,real_mass,ideal_mass,reverse)
                > view_score(view,old,real_mass,ideal_mass,reverse) => new,
            _ => old,
        }
    }
}

proof fn best_dominates(view: View, real_mass: nat, ideal_mass: nat, reverse: bool, rows: Seq<Row>,
                        start: nat, d: nat)
    requires d == start || exists|j:int| 0 <= j < rows.len() && (#[trigger] rows[j]).elapsed == Some(d),
    ensures view_score(view,d,real_mass,ideal_mass,reverse)
        <= view_score(view,best(view,real_mass,ideal_mass,reverse,rows,start),real_mass,ideal_mass,reverse),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        if rows.last().elapsed != Some(d) {
            if d != start {
                let j = choose|j:int| 0 <= j < rows.len() && (#[trigger] rows[j]).elapsed == Some(d);
                assert(rows[rows.len()-1] == rows.last());
                assert(j < prefix.len());
                assert(prefix[j] == rows[j]);
            }
            best_dominates(view,real_mass,ideal_mass,reverse,prefix,start,d);
        }
    }
}

pub closed spec fn best_deadline(view: View, real_mass: nat, ideal_mass: nat, reverse: bool) -> nat {
    let start = best(view,real_mass,ideal_mass,reverse,view.source,0);
    best(view,real_mass,ideal_mass,reverse,view.ideal,start)
}

proof fn view_optimal(view: View, real_mass: nat, ideal_mass: nat, reverse: bool, d: nat)
    ensures view_score(view,d,real_mass,ideal_mass,reverse)
        <= view_score(view,best_deadline(view,real_mass,ideal_mass,reverse),real_mass,ideal_mass,reverse),
{
    same_votes_at_cut(view.source,view.ideal,d);
    let c = cut(view.source,view.ideal,d);
    let start = best(view,real_mass,ideal_mass,reverse,view.source,0);
    if c == 0 || (exists|j:int| 0 <= j < view.source.len() && (#[trigger] view.source[j]).elapsed == Some(c)) {
        best_dominates(view,real_mass,ideal_mass,reverse,view.source,0,c);
        best_dominates(view,real_mass,ideal_mass,reverse,view.ideal,start,start);
    } else {
        best_dominates(view,real_mass,ideal_mass,reverse,view.ideal,start,c);
    }
}

pub open spec fn policy_votes(views: Seq<View>, rule: spec_fn(int) -> nat, source: bool) -> nat
    decreases views.len(),
{
    if views.len() == 0 { 0 } else {
        policy_votes(views.drop_last(),rule,source)
        + votes(if source { views.last().source } else { views.last().ideal },rule(views.len()-1))
    }
}

pub open spec fn score_for_masses(views: Seq<View>, rule: spec_fn(int) -> nat, real_mass: nat,
                                  ideal_mass: nat, reverse: bool) -> int {
    let gap = policy_votes(views,rule,true) * ideal_mass - policy_votes(views,rule,false) * real_mass;
    if reverse { -gap } else { gap }
}

proof fn score_step(views: Seq<View>, rule: spec_fn(int) -> nat, real_mass: nat, ideal_mass: nat,
                    reverse: bool)
    requires views.len() > 0,
    ensures score_for_masses(views,rule,real_mass,ideal_mass,reverse) ==
        score_for_masses(views.drop_last(),rule,real_mass,ideal_mass,reverse)
        + view_score(views.last(),rule(views.len()-1),real_mass,ideal_mass,reverse),
{
    let p = views.drop_last();
    let a = policy_votes(p,rule,true);
    let b = votes(views.last().source,rule(views.len()-1));
    let c = policy_votes(p,rule,false);
    let d = votes(views.last().ideal,rule(views.len()-1));
    assert((a+b)*ideal_mass == a*ideal_mass+b*ideal_mass) by(nonlinear_arith);
    assert((c+d)*real_mass == c*real_mass+d*real_mass) by(nonlinear_arith);
}

proof fn best_policy(views: Seq<View>, rule: spec_fn(int) -> nat, chosen: spec_fn(int) -> nat,
                     real_mass: nat, ideal_mass: nat, reverse: bool)
    requires forall|j:int| 0 <= j < views.len() ==>
        chosen(j) == best_deadline(#[trigger] views[j],real_mass,ideal_mass,reverse),
    ensures score_for_masses(views,rule,real_mass,ideal_mass,reverse)
        <= score_for_masses(views,chosen,real_mass,ideal_mass,reverse),
    decreases views.len(),
{
    if views.len() > 0 {
        let p = views.drop_last();
        assert forall|j:int| 0 <= j < p.len() implies
            chosen(j) == best_deadline(#[trigger] p[j],real_mass,ideal_mass,reverse) by {
            assert(p[j] == views[j]);
        }
        best_policy(p,rule,chosen,real_mass,ideal_mass,reverse);
        let j = views.len() - 1;
        assert(views.last() == views[j]);
        view_optimal(views.last(),real_mass,ideal_mass,reverse,rule(j));
        score_step(views,rule,real_mass,ideal_mass,reverse);
        score_step(views,chosen,real_mass,ideal_mass,reverse);
    }
}

pub open spec fn optimal_rule(views: Seq<View>, reverse: bool) -> spec_fn(int) -> nat {
    |j:int| best_deadline(views[j],total(views,true),total(views,false),reverse)
}

pub open spec fn policy_score(views: Seq<View>, rule: spec_fn(int) -> nat, reverse: bool) -> int {
    score_for_masses(views,rule,total(views,true),total(views,false),reverse)
}

// The same rule sees the same view index in both arms. Each orientation's
// whole-population extremum is attained by its own common rule.
pub proof fn adaptive_deadline(views: Seq<View>, rule: spec_fn(int) -> nat, reverse: bool)
    ensures policy_score(views,rule,reverse) <= policy_score(views,optimal_rule(views,reverse),reverse),
{
    best_policy(views,rule,optimal_rule(views,reverse),total(views,true),total(views,false),reverse);
}
}
