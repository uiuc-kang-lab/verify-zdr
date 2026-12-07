//! One response interval in a complete, finitely weighted application experiment.
mod buffered_release;
use buffered_release::{exposed, exposure_criterion, run, Policy, PublicStep};
use vstd::prelude::*;

verus! {

// V carries all other authorized observations with their original order,
// positions relative to the interval, and addressed private deliveries.
pub struct View<V> {
    pub other: V,
    pub response: Seq<PublicStep>,
}

pub struct Pair<V> {
    pub weight: nat,
    pub deployed: View<V>,
    pub hybrid: View<V>,
    // The common conceptual transport execution used to certify this row.
    pub host: Policy,
    pub history: Seq<PublicStep>,
    pub fuel: nat,
    pub ready: nat,
}

pub open spec fn certified<V>(p: Pair<V>, slot: nat) -> bool {
    p.deployed == p.hybrid || {
        &&& p.deployed.other == p.hybrid.other
        &&& !exposed(slot,p.ready,61_474,p.history,p.host,p.fuel)
        &&& p.deployed.response == run(slot,p.ready,61_474,p.history,p.host,p.fuel)
        &&& p.hybrid.response == run(slot,0,61_474,p.history,p.host,p.fuel)
    }
}

pub open spec fn weight<V>(rows: Seq<Pair<V>>) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else { rows.last().weight + weight(rows.drop_last()) }
}

pub open spec fn uncovered<V>(rows: Seq<Pair<V>>, slot: nat) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        let p = rows.last();
        uncovered(rows.drop_last(),slot) + (if certified(p,slot) { 0 } else { p.weight })
    }
}

pub open spec fn votes<V>(rows: Seq<Pair<V>>, test: spec_fn(View<V>) -> bool, deployed: bool) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        let p = rows.last();
        votes(rows.drop_last(),test,deployed) +
            (if test(if deployed { p.deployed } else { p.hybrid }) { p.weight } else { 0 })
    }
}

pub proof fn paired_votes<V>(rows: Seq<Pair<V>>, slot: nat, test: spec_fn(View<V>) -> bool)
    ensures
        votes(rows,test,true) <= votes(rows,test,false) + uncovered(rows,slot),
        votes(rows,test,false) <= votes(rows,test,true) + uncovered(rows,slot),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let p = rows.last();
        if certified(p,slot) && p.deployed != p.hybrid {
            exposure_criterion(slot,p.ready,61_474,p.history,p.host,p.fuel);
            assert(p.deployed == p.hybrid);
        }
        paired_votes(rows.drop_last(),slot,test);
    }
}

// The final premise is the independently justified hybrid-to-ideal reduction.
// All counts use the same denominator, including the ideal test probability.
pub proof fn application_gap<V>(rows: Seq<Pair<V>>, slot: nat, test: spec_fn(View<V>) -> bool,
    ideal_votes: nat, reduction_fee: nat)
    requires
        weight(rows) > 0,
        ideal_votes <= weight(rows),
        votes(rows,test,false) <= ideal_votes + reduction_fee,
        ideal_votes <= votes(rows,test,false) + reduction_fee,
    ensures
        votes(rows,test,true) <= ideal_votes + reduction_fee + uncovered(rows,slot),
        ideal_votes <= votes(rows,test,true) + reduction_fee + uncovered(rows,slot),
{
    paired_votes(rows,slot,test);
}
}
