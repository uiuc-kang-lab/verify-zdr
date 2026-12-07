//! The public minimax mixture for one view with two exact elapsed values.
use vstd::prelude::*;

verus! {

pub type Test = spec_fn(Option<nat>) -> bool;
pub type Law<Obs> = Seq<(Obs,nat)>;

pub open spec fn public_elapsed(low:nat, high:nat, fast:nat, slow:nat, rank:nat) -> nat {
    if rank < low + high { fast } else { slow }
}

pub open spec fn fast_rank_count(threshold:nat, size:nat) -> nat
    decreases size,
{
    if size == 0 { 0 } else {
        let previous = (size-1) as nat;
        fast_rank_count(threshold,previous) + if previous < threshold { 1nat } else { 0nat }
    }
}

proof fn rank_count(threshold:nat, size:nat)
    ensures fast_rank_count(threshold,size) == if size < threshold { size } else { threshold },
    decreases size,
{
    if size > 0 {
        rank_count(threshold,(size-1) as nat);
    }
}

pub proof fn public_rank_realizes_midpoint(low:nat, high:nat, mass:nat, fast:nat, slow:nat)
    requires low <= high <= mass, mass > 0, fast < slow,
    ensures fast_rank_count(low + high,2 * mass) == low + high,
        forall|rank:nat| rank < 2 * mass ==>
            (#[trigger] public_elapsed(low,high,fast,slow,rank) == fast <==> rank < low + high),
        forall|rank:nat| rank < 2 * mass && rank >= low + high ==>
            #[trigger] public_elapsed(low,high,fast,slow,rank) == slow,
{
    rank_count(low+high,2*mass);
}

// All outcomes on each arm lie at exactly fast or slow.
pub open spec fn votes(mass:nat, fast_mass:nat, fast:nat, slow:nat, test:Test) -> nat {
    (if test(Some(fast)) { fast_mass } else { 0nat })
        + (if test(Some(slow)) { (mass-fast_mass) as nat } else { 0nat })
}

pub open spec fn deadline(at:nat) -> Test {
    |elapsed:Option<nat>| elapsed is Some && elapsed.unwrap() <= at
}

// The real probability minus the midpoint probability is this signed
// numerator divided by 2 * mass for every common Boolean timing test.
pub open spec fn midpoint_delta(mass:nat, actual:nat, low:nat, high:nat, fast:nat, slow:nat, test:Test) -> int {
    2 * votes(mass,actual,fast,slow,test) as int - votes(2*mass,low+high,fast,slow,test) as int
}

pub proof fn midpoint_controls_every_test(mass:nat, actual:nat, low:nat, high:nat,
    fast:nat, slow:nat, test:Test,
)
    requires mass > 0, low <= actual <= high <= mass, fast < slow,
    ensures -(high as int - low as int) <= midpoint_delta(mass,actual,low,high,fast,slow,test)
        <= high as int - low as int,
{
    if test(Some(fast)) {
        if test(Some(slow)) {
            assert(midpoint_delta(mass,actual,low,high,fast,slow,test) == 0);
        } else {
            assert(midpoint_delta(mass,actual,low,high,fast,slow,test) == 2*actual as int - low as int - high as int);
        }
    } else if test(Some(slow)) {
        assert(midpoint_delta(mass,actual,low,high,fast,slow,test) == low as int + high as int - 2*actual as int);
    } else {
        assert(midpoint_delta(mass,actual,low,high,fast,slow,test) == 0);
    }
}

pub proof fn endpoint_signs_are_attained(mass:nat, low:nat, high:nat, fast:nat, slow:nat, cut:nat)
    requires mass > 0, low <= high <= mass, fast <= cut < slow,
    ensures midpoint_delta(mass,low,low,high,fast,slow,deadline(cut)) == low as int - high as int,
        midpoint_delta(mass,high,low,high,fast,slow,deadline(cut)) == high as int - low as int,
{
    let test = deadline(cut);
    assert(test(Some(fast)) && !test(Some(slow)));
}

// With common denominator mass * ideal_mass, this signed numerator
// compares the actual fast mass against any ideal deadline probability.
pub open spec fn delta(mass:nat, actual:nat, ideal_mass:nat, ideal_votes:nat) -> int {
    (ideal_mass as int) * (actual as int) - (mass as int) * (ideal_votes as int)
}

pub proof fn endpoint_lower_bound(mass:nat, low:nat, high:nat, ideal_mass:nat, ideal_votes:nat)
    requires mass > 0, low <= high <= mass, ideal_mass > 0, ideal_votes <= ideal_mass,
    ensures ({
        let left = delta(mass,low,ideal_mass,ideal_votes);
        let right = delta(mass,high,ideal_mass,ideal_votes);
        let span = (ideal_mass as int) * (high as int - low as int);
        let offset = 2 * (mass as int) * (ideal_votes as int) - (ideal_mass as int) * (low as int + high as int);
        &&& -2 * left >= span || 2 * right >= span
        &&& offset >= 0 ==> -2 * left >= span
        &&& offset <= 0 ==> 2 * right >= span
        &&& offset > 0 ==> -2 * left > span
        &&& offset < 0 ==> 2 * right > span
        &&& offset == 0 ==> -2 * left == span && 2 * right == span
    }),
{
    let left = delta(mass,low,ideal_mass,ideal_votes);
    let right = delta(mass,high,ideal_mass,ideal_votes);
    let span = (ideal_mass as int) * (high as int - low as int);
    let offset = 2 * (mass as int) * (ideal_votes as int) - (ideal_mass as int) * (low as int + high as int);
    assert(-2*left == span + offset && 2*right == span - offset) by(nonlinear_arith)
        requires
            left == (ideal_mass as int) * (low as int) - (mass as int) * (ideal_votes as int),
            right == (ideal_mass as int) * (high as int) - (mass as int) * (ideal_votes as int),
            span == (ideal_mass as int) * (high as int - low as int),
            offset == 2 * (mass as int) * (ideal_votes as int) - (ideal_mass as int) * (low as int + high as int);
}

// An arbitrary competing law may include other timings or absent returns.
pub open spec fn event_mass<Obs>(law:Law<Obs>, test:spec_fn(Obs) -> bool) -> nat
    decreases law.len(),
{
    if law.len() == 0 { 0 } else {
        let row = law.last();
        event_mass(law.drop_last(),test) + if test(row.0) { row.1 } else { 0nat }
    }
}

pub proof fn event_mass_le_total<Obs>(law:Law<Obs>, test:spec_fn(Obs) -> bool)
    ensures event_mass(law,test) <= event_mass(law,|_| true),
    decreases law.len(),
{
    if law.len() > 0 {
        event_mass_le_total(law.drop_last(),test);
    }
}

pub proof fn arbitrary_ideal_deadline(mass:nat, low:nat, high:nat, fast:nat, slow:nat, cut:nat, ideal:Law<Option<nat>>)
    requires mass > 0, low <= high <= mass, fast <= cut < slow, event_mass(ideal,|_| true) > 0,
    ensures ({
        let test = deadline(cut);
        let ideal_mass = event_mass(ideal,|_| true);
        let ideal_votes = event_mass(ideal,test);
        let left = delta(mass,votes(mass,low,fast,slow,test),ideal_mass,ideal_votes);
        let right = delta(mass,votes(mass,high,fast,slow,test),ideal_mass,ideal_votes);
        let span = (ideal_mass as int) * (high as int - low as int);
        -2 * left >= span || 2 * right >= span
    }),
{
    let test = deadline(cut);
    let ideal_mass = event_mass(ideal,|_| true);
    let ideal_votes = event_mass(ideal,test);
    assert(test(Some(fast)) && !test(Some(slow)));
    event_mass_le_total(ideal,test);
    endpoint_lower_bound(mass,low,high,ideal_mass,ideal_votes);
}

pub open spec fn component_mix(mass:nat, fast_mass:nat, fast_votes:nat, slow_votes:nat) -> nat {
    fast_mass * fast_votes + ((mass-fast_mass) as nat) * slow_votes
}

// Component laws are the same in the real and ideal mixtures, with a
// common weight scale. Each component can carry full correlated observations.
pub proof fn shared_component_midpoint<Obs>(mass:nat, actual:nat, low:nat, high:nat,
    fast:Law<Obs>, slow:Law<Obs>, test:spec_fn(Obs) -> bool, component_mass:nat,
)
    requires mass > 0, low <= actual <= high <= mass, component_mass > 0,
        event_mass(fast,|_| true) == component_mass, event_mass(slow,|_| true) == component_mass,
    ensures ({
        let f = event_mass(fast,test);
        let s = event_mass(slow,test);
        let signed = 2 * component_mix(mass,actual,f,s) as int - component_mix(2*mass,low+high,f,s) as int;
        let span = high as int - low as int;
        &&& signed == (2*actual as int - low as int - high as int) * (f as int - s as int)
        &&& -span * component_mass as int <= signed <= span * component_mass as int
    }),
{
    event_mass_le_total(fast,test);
    event_mass_le_total(slow,test);
    let f = event_mass(fast,test);
    let s = event_mass(slow,test);
    let other = (mass-actual) as nat;
    let candidate_other = (2*mass-low-high) as nat;
    let actual_mix = component_mix(mass,actual,f,s);
    let ideal_mix = component_mix(2*mass,low+high,f,s);
    let displacement = 2*actual as int - low as int - high as int;
    let component_gap = f as int - s as int;
    let span = high as int - low as int;
    assert(2 * actual_mix as int - ideal_mix as int == displacement * component_gap) by(nonlinear_arith)
        requires actual_mix as int == actual as int * f as int + other as int * s as int,
            ideal_mix as int == (low as int + high as int) * f as int + candidate_other as int * s as int,
            other as int == mass as int - actual as int,
            candidate_other as int == 2*mass as int - low as int - high as int,
            displacement == 2*actual as int - low as int - high as int,
            component_gap == f as int - s as int;
    assert(-span * component_mass as int <= displacement * component_gap <= span * component_mass as int)
        by(nonlinear_arith) requires -span <= displacement <= span,
            -(component_mass as int) <= component_gap <= component_mass as int;
}

}
