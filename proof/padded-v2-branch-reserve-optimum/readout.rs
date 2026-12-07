//! The release price readout decreases when qualified original reserves grow.
use crate::{adaptive_law as law, optimum};
use vstd::prelude::*;

verus! {

pub struct FixedTerm {
    pub num: nat,
    pub den: nat,
    pub scale: nat,
}

pub struct Arm {
    pub total: nat,
    pub before: nat,
    pub after: nat,
    pub scale: nat,
}

pub struct Tape {
    pub weight: nat,
    pub left: Arm,
    pub right: Arm,
    pub packet: FixedTerm,
    pub uncovered_left: FixedTerm,
    pub uncovered_right: FixedTerm,
}

pub open spec fn fixed(t: FixedTerm, common: nat) -> bool {
    t.den > 0 && t.den * t.scale == common
}

pub open spec fn ordered(arm: Arm, common: nat) -> bool {
    arm.total > 0 && arm.before <= arm.after <= arm.total && arm.total * arm.scale == common
}

pub open spec fn valid(t: Tape, common: nat) -> bool {
    ordered(t.left, common) && ordered(t.right, common) && fixed(t.packet, common)
        && fixed(t.uncovered_left, common) && fixed(t.uncovered_right, common)
}

pub open spec fn lost(arm: Arm, after: bool) -> nat {
    ((arm.total - (if after { arm.after } else { arm.before })) as nat) * arm.scale
}

// These five terms retain their original denominators through the exact
// integer scales in valid(). Only the two exterior numerators change.
pub open spec fn raw(t: Tape, after: bool) -> nat {
    lost(t.left, after) + lost(t.right, after) + t.packet.num * t.packet.scale
        + t.uncovered_left.num * t.uncovered_left.scale + t.uncovered_right.num * t.uncovered_right.scale
}

pub open spec fn clip(amount: nat, denominator: nat) -> nat {
    if amount <= denominator { amount } else { denominator }
}

pub proof fn clip_monotone(lower: nat, higher: nat, denominator: nat)
    requires lower <= higher,
    ensures clip(lower, denominator) <= clip(higher, denominator),
{}

proof fn loss_reduction(arm: Arm, common: nat)
    requires ordered(arm, common),
    ensures lost(arm, false) == lost(arm, true) + ((arm.after - arm.before) as nat) * arm.scale,
{
    let old = (arm.total - arm.before) as nat;
    let new = (arm.total - arm.after) as nat;
    let gain = (arm.after - arm.before) as nat;
    let s = arm.scale;
    assert(old * s == new * s + gain * s) by(nonlinear_arith) requires old == new + gain;
}

pub proof fn per_tape(t: Tape, common: nat)
    requires common > 0, valid(t, common),
    ensures raw(t, true) <= raw(t, false),
        raw(t, false) == raw(t, true) + ((t.left.after - t.left.before) as nat) * t.left.scale
            + ((t.right.after - t.right.before) as nat) * t.right.scale,
        clip(raw(t, true), common) <= clip(raw(t, false), common),
{
    loss_reduction(t.left, common);
    loss_reduction(t.right, common);
    clip_monotone(raw(t, true), raw(t, false), common);
}

pub open spec fn weight(tapes: Seq<Tape>) -> nat {
    law::sum(tapes, |t: Tape| t.weight)
}

pub open spec fn weighted_term(t: Tape, after: bool, clipped: bool, common: nat) -> nat {
    t.weight * (if clipped { clip(raw(t, after), common) } else { raw(t, after) })
}

pub open spec fn weighted(tapes: Seq<Tape>, after: bool, clipped: bool, common: nat) -> nat {
    law::sum(tapes, |t: Tape| weighted_term(t, after, clipped, common))
}

pub open spec fn largest(tapes: Seq<Tape>, after: bool, common: nat) -> nat
    decreases tapes.len(),
{
    if tapes.len() == 0 {
        0
    } else {
        let t = tapes.last();
        let old = largest(tapes.drop_last(), after, common);
        let current = if t.weight > 0 { clip(raw(t, after), common) } else { 0nat };
        if old <= current { current } else { old }
    }
}

proof fn max_monotone(tapes: Seq<Tape>, common: nat)
    requires common > 0, forall|j: int| 0 <= j < tapes.len() && (#[trigger] tapes[j]).weight > 0
        ==> valid(tapes[j], common),
    ensures largest(tapes, true, common) <= largest(tapes, false, common),
    decreases tapes.len(),
{
    if tapes.len() > 0 {
        let prev = tapes.drop_last();
        assert forall|j: int| 0 <= j < prev.len() && (#[trigger] prev[j]).weight > 0
            implies valid(prev[j], common) by { assert(prev[j] == tapes[j]); }
        max_monotone(prev, common);
        let row = tapes.last();
        assert(row == tapes[tapes.len() - 1]);
        if row.weight > 0 {
            per_tape(row, common);
        }
    }
}

pub proof fn exact_release_readout(tapes: Seq<Tape>, common: nat)
    requires common > 0, weight(tapes) > 0,
        forall|j: int| 0 <= j < tapes.len() && (#[trigger] tapes[j]).weight > 0 ==> valid(tapes[j], common),
    ensures ({
        let denominator = common * weight(tapes);
        let raw_before = weighted(tapes, false, false, common);
        let raw_after = weighted(tapes, true, false, common);
        &&& denominator > 0
        &&& raw_after <= raw_before
        &&& clip(raw_after, denominator) <= clip(raw_before, denominator)
        &&& weighted(tapes, true, true, common) <= weighted(tapes, false, true, common)
        &&& largest(tapes, true, common) <= largest(tapes, false, common)
    }),
{
    let raw_after = |t: Tape| weighted_term(t, true, false, common);
    let raw_before = |t: Tape| weighted_term(t, false, false, common);
    let after = |t: Tape| weighted_term(t, true, true, common);
    let before = |t: Tape| weighted_term(t, false, true, common);
    assert forall|j: int| 0 <= j < tapes.len()
        implies raw_after(#[trigger] tapes[j]) <= raw_before(tapes[j])
            && after(tapes[j]) <= before(tapes[j]) by {
        let t = tapes[j];
        if t.weight > 0 {
            per_tape(t, common);
        }
        let l = raw(t, true);
        let r = raw(t, false);
        let x = clip(l, common);
        let y = clip(r, common);
        assert(t.weight * l <= t.weight * r && t.weight * x <= t.weight * y) by(nonlinear_arith)
            requires t.weight == 0 || (l <= r && x <= y);
    }
    optimum::sum_monotone(tapes, raw_after, raw_before);
    optimum::sum_monotone(tapes, after, before);
    let volume = weight(tapes);
    assert(common * volume > 0) by(nonlinear_arith) requires common > 0, volume > 0;
    clip_monotone(weighted(tapes, true, false, common), weighted(tapes, false, false, common), common * volume);
    max_monotone(tapes, common);
}

}
