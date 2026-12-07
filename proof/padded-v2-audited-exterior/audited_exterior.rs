//! Price both unchanged exterior arms from certified original graph reserves.
use crate::{action_minimum as actions, all_policy, all_policy_application as app, envelope as host,
    hybrid, mixture as mix, native_scored as native, optional_host_mixture as opt,
    serial_timing as serial, soundness, timing_session as timed, uniform};
use app::same_row as paired;
use confined_boundary::{effects::Hash, finite_oracle as f, noise_nk::Primitives};
use roster::{noise, support, workers as w};
use vstd::prelude::*;

verus! {

pub type Limits<X> = spec_fn((w::Rows,X)) -> nat;

pub open spec fn available<L,X,M,Z,Q,V>(original: app::Original<L,X,M,Z,Q,V>) -> Limits<X> {
    |x: (w::Rows,X)| {
        if (original.source.root_authorized)(x) {
            let (left,right,_) = (original.map)(x);
            actions::reserve((original.source.graph)(x),left,right,
                original.arm.history,original.arm.width,original.arm.depth)
        } else { 0 }
    }
}

pub open spec fn at_limits<L,X,M,Z,Q,V>(
    original: app::Original<L,X,M,Z,Q,V>, limits: Limits<X>,
) -> app::Original<L,X,M,Z,Q,V> {
    app::Original {
        source: soundness::Source { priced_reserve: limits, ..original.source },
        ..original
    }
}

pub open spec fn original_roots_checked<L,X,M,Z,Q,V>(
    original: app::Original<L,X,M,Z,Q,V>, roster: hybrid::Roster, tape: Z,
    allowed: soundness::SerialAuthority<Q,V>, registry: app::Registry<Q,V>,
) -> bool {
    let rows = soundness::attached_rows(roster,original.kernel);
    forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> {
        let x = rows[i].0;
        &&& (original.map)(x).2 == tape
        &&& (original.source.root_authorized)(x) ==>
            all_policy::checked((original.source.graph)(x),original.arm.left,original.arm.right,
                allowed,registry,original.arm.width)
    }
}

pub open spec fn within_available<L,X,M,Z,Q,V>(
    original: app::Original<L,X,M,Z,Q,V>, roster: hybrid::Roster, limits: Limits<X>,
) -> bool {
    let rows = soundness::attached_rows(roster,original.kernel);
    forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==>
        limits(rows[i].0) <= available(original)(rows[i].0)
}

pub proof fn same_source_at_limits<L,X,M,Z,Q,V>(
    original: app::Original<L,X,M,Z,Q,V>, limits: Limits<X>,
)
    ensures ({
        let chosen = at_limits(original,limits);
        &&& chosen.arm == original.arm && chosen.map == original.map
        &&& chosen.kernel == original.kernel && chosen.copies == original.copies
        &&& chosen.source.graph == original.source.graph
        &&& chosen.source.root_authorized == original.source.root_authorized
        &&& chosen.source.packet_covered == original.source.packet_covered
        &&& chosen.source.priced_reserve == limits
    }),
{}

pub proof fn unauthorised_has_zero<L,X,M,Z,Q,V>(original:app::Original<L,X,M,Z,Q,V>, row:(w::Rows,X))
    requires !(original.source.root_authorized)(row),
    ensures available(original)(row) == 0,
{}

pub proof fn exact_available_limits<L,X,M,Z,Q,V>(original:app::Original<L,X,M,Z,Q,V>, roster:hybrid::Roster)
    ensures within_available(original,roster,available(original)),
{}

pub proof fn rooted_at_limits<L,X,M,Z,Q,V>(
    original: app::Original<L,X,M,Z,Q,V>, roster: hybrid::Roster, tape: Z,
    allowed: soundness::SerialAuthority<Q,V>, registry: app::Registry<Q,V>, limits: Limits<X>,
)
    requires original_roots_checked(original,roster,tape,allowed,registry),
        within_available(original,roster,limits),
    ensures app::rooted(at_limits(original,limits),roster,tape,allowed,registry),
{
    let rows = soundness::attached_rows(roster,original.kernel);
    let arm = original.arm;
    let chosen = at_limits(original,limits);
    assert forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies {
        let x = rows[i].0;
        let (left,right,_) = (chosen.map)(x);
        let graph = (chosen.source.graph)(x);
        if (chosen.source.root_authorized)(x) {
            &&& all_policy::checked(graph,arm.left,arm.right,allowed,registry,arm.width)
            &&& (chosen.source.priced_reserve)(x) <= actions::reserve(graph,left,right,arm.history,arm.width,arm.depth)
        } else {
            (chosen.source.priced_reserve)(x) == 0
        }
    } by {
        let x = rows[i].0;
        assert(limits(x) <= available(original)(x));
        if !(chosen.source.root_authorized)(x) { unauthorised_has_zero(original,x); }
    }
}

pub open spec fn measured_at_limits<L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    roster: hybrid::Roster, original_real: app::Original<L,X,M,Z,Q,V>, original_ideal: app::Original<R,Y,I,Z,Q,V>,
    witness: paired::Trial<X,Y,serial::Session<B,C,G,K,Q,V>,M,I,Z,Q,V>,
    left_limits: Limits<X>, right_limits: Limits<Y>,
) -> uniform::Audit {
    soundness::measured(roster,app::side(original_real,witness.real_cuts),app::side(original_ideal,witness.ideal_cuts),
        at_limits(original_real,left_limits).source,at_limits(original_ideal,right_limits).source)
}

pub proof fn measured_on_original_rows<L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    roster: hybrid::Roster, original_real: app::Original<L,X,M,Z,Q,V>, original_ideal: app::Original<R,Y,I,Z,Q,V>,
    witness: paired::Trial<X,Y,serial::Session<B,C,G,K,Q,V>,M,I,Z,Q,V>,
    left_limits: Limits<X>, right_limits: Limits<Y>,
)
    ensures ({
        let new = measured_at_limits(roster,original_real,original_ideal,witness,left_limits,right_limits);
        let old = soundness::measured(roster,app::side(original_real,witness.real_cuts),app::side(original_ideal,witness.ideal_cuts),
            original_real.source,original_ideal.source);
        &&& new.retained_real == f::expectation(soundness::attached_rows(roster,original_real.kernel),left_limits)
        &&& new.retained_ideal == f::expectation(soundness::attached_rows(roster,original_ideal.kernel),right_limits)
        &&& new.uncovered_real == old.uncovered_real && new.uncovered_ideal == old.uncovered_ideal
    }),
{
    same_source_at_limits(original_real,left_limits);
    same_source_at_limits(original_ideal,right_limits);
}

pub proof fn original_trial<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    setup: timed::Setup<P,B,C,G,K,Q,V,Z>, enrollment: opt::Enrollment<Q,V>, roster: hybrid::Roster,
    body: native::Body<B,C,G,K,Q,V>, fuel: nat, tape: Z,
    original_real: app::Original<L,X,M,Z,Q,V>, original_ideal: app::Original<R,Y,I,Z,Q,V>,
    left_limits: Limits<X>, right_limits: Limits<Y>,
    witness: paired::Trial<X,Y,serial::Session<B,C,G,K,Q,V>,M,I,Z,Q,V>,
    allowed: soundness::SerialAuthority<Q,V>, registry: app::Registry<Q,V>, bound: app::Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, host::lawful(setup.policy,tape,allowed),
        original_roots_checked(original_real,roster,tape,allowed,registry),
        original_roots_checked(original_ideal,roster,tape,allowed,registry),
        within_available(original_real,roster,left_limits), within_available(original_ideal,roster,right_limits),
        ({
            let fixed = opt::on_tape(setup,tape);
            let game = opt::game_on_tape::<D,_,_,_,_,_,_,_,_>(setup,enrollment,roster,body,fuel,tape);
            let l = app::side(original_real,witness.real_cuts);
            let r = app::side(original_ideal,witness.ideal_cuts);
            let a = opt::counts(setup,roster,l);
            let b = opt::counts(setup,roster,r);
            let packet = hybrid::ballots::packet::<N,_>(
                roster,game.driver,game.initial,fuel,witness.packet_precision,witness.masses);
            let row = witness.row;
            let audit = measured_at_limits(roster,original_real,original_ideal,witness,left_limits,right_limits);
            &&& app::packet_qualified::<N,D,_,_,_,_,_,_,_,_,_,_,_>(fixed,enrollment,game,original_real,witness.real_cuts,true)
            &&& app::packet_qualified::<N,D,_,_,_,_,_,_,_,_,_,_,_>(fixed,enrollment,game,original_ideal,witness.ideal_cuts,false)
            &&& row.tape == tape && row.allowance <= bound.allowance
            &&& opt::recorded(row.real,a) && opt::recorded(row.ideal,b)
            &&& row.real_scale * row.real.total == bound.real_denominator
            &&& row.ideal_scale * row.ideal.total == bound.ideal_denominator
            &&& witness.packet_precision > 0
            &&& hybrid::ballots::qualified::<N,_>(roster,seq![],game.driver,game.initial,fuel,witness.masses)
            &&& bound.precision * uniform::compact_budget(a,b,packet,audit)
                <= (packet.precision * packet.roster) * (row.allowance * a.total * b.total)
        }),
    ensures mix::qualified(witness.row,bound.real_denominator,bound.ideal_denominator,bound.precision),
        witness.row.tape == tape, witness.row.allowance <= bound.allowance,
{
    let r = at_limits(original_real,left_limits);
    let i = at_limits(original_ideal,right_limits);
    rooted_at_limits(original_real,roster,tape,allowed,registry,left_limits);
    rooted_at_limits(original_ideal,roster,tape,allowed,registry,right_limits);
    same_source_at_limits(original_real,left_limits);
    same_source_at_limits(original_ideal,right_limits);
    paired::original_trial::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        setup,enrollment,roster,body,fuel,tape,r,i,witness,allowed,registry,bound);
}

pub proof fn across_class<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    base: timed::Setup<P,B,C,G,K,Q,V,Z>, admitted: spec_fn(app::Policy<Z,Q,V>) -> bool,
    enrollment: opt::Enrollment<Q,V>, roster: hybrid::Roster, body: native::Body<B,C,G,K,Q,V>, fuel: nat,
    tapes: f::Law<Z>, qualified_support: Set<Z>,
    original_real: spec_fn(Z) -> app::Original<L,X,M,Z,Q,V>, original_ideal: spec_fn(Z) -> app::Original<R,Y,I,Z,Q,V>,
    left_limits: spec_fn(Z) -> Limits<X>, right_limits: spec_fn(Z) -> Limits<Y>,
    witness: spec_fn(app::Policy<Z,Q,V>,Z) -> paired::Trial<X,Y,serial::Session<B,C,G,K,Q,V>,M,I,Z,Q,V>,
    allowed: soundness::SerialAuthority<Q,V>, registry: app::Registry<Q,V>, bound:app::Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, f::weight(tapes) > 0,
        bound.real_denominator > 0, bound.ideal_denominator > 0, bound.precision > 0,
        forall|i:int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> qualified_support.contains(tapes[i].0),
        forall|z:Z| #[trigger] qualified_support.contains(z) ==> ({
            &&& original_roots_checked(original_real(z),roster,z,allowed,registry)
            &&& original_roots_checked(original_ideal(z),roster,z,allowed,registry)
            &&& within_available(original_real(z),roster,left_limits(z))
            &&& within_available(original_ideal(z),roster,right_limits(z))
        }),
        forall|policy:app::Policy<Z,Q,V>,z:Z|
            admitted(policy) && host::lawful(policy,z,allowed) && qualified_support.contains(z) ==>
            paired::native_trial::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(app::on_policy(base,policy),
                enrollment,roster,body,fuel,z,at_limits(original_real(z),left_limits(z)),at_limits(original_ideal(z),right_limits(z)),
                #[trigger] witness(policy,z),bound),
    ensures forall|policy:app::Policy<Z,Q,V>|
        admitted(policy) && app::lawful_on_support(policy,qualified_support,allowed)
            ==> #[trigger] paired::class_bound(tapes,witness,policy,bound),
{
    let repriced_real = |z:Z| at_limits(original_real(z),left_limits(z));
    let repriced_ideal = |z:Z| at_limits(original_ideal(z),right_limits(z));
    assert forall|z:Z| #[trigger] qualified_support.contains(z) implies
        app::rooted(repriced_real(z),roster,z,allowed,registry)
        && app::rooted(repriced_ideal(z),roster,z,allowed,registry) by {
        rooted_at_limits(original_real(z),roster,z,allowed,registry,left_limits(z));
        rooted_at_limits(original_ideal(z),roster,z,allowed,registry,right_limits(z));
    }
    paired::across_class::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        base,admitted,enrollment,roster,body,fuel,tapes,qualified_support,
        repriced_real,repriced_ideal,witness,allowed,registry,bound);
}

}
