//! Compose policy-independent indexed cut certificates and the original weighted ballot bound.
use crate::{all_policy_application as app, clipped, covered_arm, envelope as host, hybrid,
    indexed_covered_arm as covered, indexed_application as index, mixture as mix,
    native_scored as native, optional_host_mixture as opt, policy_cuts, prepending_terminal as terminal,
    selected_source as selected, serial_timing as serial, soundness, timing_session as timed, uniform};
use crate::all_policy_application::same_row;
use crate::hybrid::ballots;
use confined_boundary::{effects::Hash, finite_oracle as f, noise_nk::Primitives};
use roster::{noise, support};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Arm<L, X, M, Z, B, C, G, K, Q, V> {
    pub original: app::Original<L, X, M, Z, Q, V>,
    pub cuts: app::PacketCuts<X, serial::Session<B, C, G, K, Q, V>, M, Q, V>,
    pub source: covered_arm::Source<X, M, B, C, G, K, Q, V>,
}

pub open spec fn certified_arm<N: noise::Primitives, D: Hash, P: Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>,
    source: selected::Source<Q, V>, roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>,
    fuel: nat, tape: Z, arm: Arm<L, X, M, Z, B, C, G, K, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: app::Registry<Q, V>, bit: bool,
) -> bool {
    let fixed = opt::on_tape(base, tape);
    let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(base, enrollment, roster, body, fuel, tape);
    &&& arm.source.allowed == allowed
    &&& app::rooted(arm.original, roster, tape, allowed, registry)
    &&& covered::original_arm::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
        fixed, enrollment, source, game, arm.original, arm.cuts, arm.source, bit)
}

// These are the score and budget conjuncts of native_trial. Their packet arm
// qualification conjuncts are established separately from the local cuts.
pub open spec fn scored_trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tape: Z,
    real_arm: Arm<L, X, M, Z, B, C, G, K, Q, V>, ideal_arm: Arm<R, Y, I, Z, B, C, G, K, Q, V>,
    witness: same_row::Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>, bound: app::Limit,
) -> bool {
    let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, tape);
    let l = app::side(real_arm.original, real_arm.cuts);
    let r = app::side(ideal_arm.original, ideal_arm.cuts);
    let row = witness.row;
    let packet = ballots::packet::<N, _>(roster, game.driver, game.initial, fuel, witness.packet_precision, witness.masses);
    let a = opt::counts(p, roster, l);
    let b = opt::counts(p, roster, r);
    let audit = soundness::measured(roster, l, r, real_arm.original.source, ideal_arm.original.source);
    &&& witness.real_cuts == real_arm.cuts && witness.ideal_cuts == ideal_arm.cuts
    &&& row.tape == tape && row.allowance <= bound.allowance
    &&& opt::recorded(row.real, a) && opt::recorded(row.ideal, b)
    &&& row.real_scale * row.real.total == bound.real_denominator
    &&& row.ideal_scale * row.ideal.total == bound.ideal_denominator
    &&& witness.packet_precision > 0
    &&& ballots::qualified::<N, _>(roster, seq![], game.driver, game.initial, fuel, witness.masses)
    &&& bound.precision * uniform::compact_budget(a, b, packet, audit)
        <= (packet.precision * packet.roster) * (row.allowance * a.total * b.total)
}

proof fn qualify_arm<N: noise::Primitives, D: Hash, P: Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, policy: app::Policy<Z, Q, V>,
    enrollment: opt::Enrollment<Q, V>, source: selected::Source<Q, V>,
    roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>, fuel: nat, tape: Z,
    arm: Arm<L, X, M, Z, B, C, G, K, Q, V>, allowed: soundness::SerialAuthority<Q, V>,
    registry: app::Registry<Q, V>, bit: bool,
)
    requires host::lawful(policy, tape, allowed),
        certified_arm::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
            base, enrollment, source, roster, body, fuel, tape, arm, allowed, registry, bit),
    ensures ({
        let p = app::on_policy(base, policy);
        let fixed = opt::on_tape(p, tape);
        let indexed = index::enrollment_on(enrollment, selected::selected(fixed, source));
        let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, indexed, roster, body, fuel, tape);
        app::packet_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
            fixed, indexed, game, arm.original, arm.cuts, bit)
    }),
{
    let fixed = opt::on_tape(base, tape);
    let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(base, enrollment, roster, body, fuel, tape);
    let p = app::on_policy(base, policy);
    let selected_setup = opt::on_tape(p, tape);
    assert(policy_cuts::with_policy(fixed, policy) == selected_setup);
    let indexed = index::enrollment_on(enrollment, selected::selected(selected_setup, source));
    let selected_game = policy_cuts::selected_game::<D, _, _, _, _, _, _, _, _>(
        selected_setup, indexed.boundary, indexed.returned, indexed.terminal, game);
    assert(selected_game == opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(
        p, indexed, roster, body, fuel, tape));
    covered::packet_qualified_for_any_policy::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
        fixed, enrollment, source, game, arm.original, arm.cuts, arm.source, bit, policy);
}

pub proof fn original_trial_from_cuts<
    N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z,
>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, policy: app::Policy<Z, Q, V>,
    enrollment: opt::Enrollment<Q, V>, source: selected::Source<Q, V>, original_terminal: terminal::Source<Q, V>,
    roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>, fuel: nat, tape: Z,
    real_arm: Arm<L, X, M, Z, B, C, G, K, Q, V>, ideal_arm: Arm<R, Y, I, Z, B, C, G, K, Q, V>,
    witness: same_row::Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: app::Registry<Q, V>, bound: app::Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, host::lawful(policy, tape, allowed),
        selected::agrees(opt::on_tape(app::on_policy(base, policy), tape), source, original_terminal),
        certified_arm::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
            base, enrollment, source, roster, body, fuel, tape, real_arm, allowed, registry, true),
        certified_arm::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
            base, enrollment, source, roster, body, fuel, tape, ideal_arm, allowed, registry, false),
        scored_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
            app::on_policy(base, policy), index::enrollment_on(enrollment, original_terminal), roster, body,
            fuel, tape, real_arm, ideal_arm, witness, bound),
    ensures ({
        let p = app::on_policy(base, policy);
        let actual = index::enrollment_on(enrollment, original_terminal);
        let indexed = index::enrollment_on(enrollment, selected::selected(opt::on_tape(p, tape), source));
        &&& opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, actual, roster, body, fuel, tape)
            =~= opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, indexed, roster, body, fuel, tape)
        &&& mix::qualified(witness.row, bound.real_denominator, bound.ideal_denominator, bound.precision)
        &&& witness.row.tape == tape && witness.row.allowance <= bound.allowance
    }),
{
    let p = app::on_policy(base, policy);
    let fixed = opt::on_tape(p, tape);
    let actual = index::enrollment_on(enrollment, original_terminal);
    let indexed = index::enrollment_on(enrollment, selected::selected(fixed, source));
    selected::same_experiment::<D, _, _, _, _, _, _, _, _>(fixed, enrollment.boundary, enrollment.returned,
        source, original_terminal, roster, body, enrollment.epoch, enrollment.address, fuel);
    assert(opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, actual, roster, body, fuel, tape)
        =~= opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, indexed, roster, body, fuel, tape));
    qualify_arm::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
        base, policy, enrollment, source, roster, body, fuel, tape, real_arm, allowed, registry, true);
    qualify_arm::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
        base, policy, enrollment, source, roster, body, fuel, tape, ideal_arm, allowed, registry, false);
    same_row::original_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
        p, indexed, roster, body, fuel, tape, real_arm.original, ideal_arm.original, witness, allowed,
        registry, bound);
}

pub proof fn weighted_application<
    N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z,
>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>,
    source: selected::Source<Q, V>, original_terminal: spec_fn(app::Policy<Z, Q, V>, Z) -> terminal::Source<Q, V>,
    roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>, fuel: nat,
    tapes: f::Law<Z>, positive_support: Set<Z>,
    real_arms: spec_fn(Z) -> Arm<L, X, M, Z, B, C, G, K, Q, V>,
    ideal_arms: spec_fn(Z) -> Arm<R, Y, I, Z, B, C, G, K, Q, V>,
    witness: spec_fn(app::Policy<Z, Q, V>, Z) -> same_row::Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: app::Registry<Q, V>, bound: app::Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, f::weight(tapes) > 0,
        bound.real_denominator > 0, bound.ideal_denominator > 0, bound.precision > 0,
        forall|i: int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> positive_support.contains(tapes[i].0),
        forall|z: Z| #[trigger] positive_support.contains(z) ==> exists|i: int|
            0 <= i < tapes.len() && (#[trigger] tapes[i]).0 == z && tapes[i].1 > 0,
        forall|z: Z| #[trigger] positive_support.contains(z) ==> {
            &&& certified_arm::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
                base, enrollment, source, roster, body, fuel, z, real_arms(z), allowed, registry, true)
            &&& certified_arm::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
                base, enrollment, source, roster, body, fuel, z, ideal_arms(z), allowed, registry, false)
        },
        forall|policy: app::Policy<Z, Q, V>, z: Z| positive_support.contains(z) && host::lawful(policy, z, allowed)
            ==> ({
                let p = app::on_policy(base, policy);
                let original = original_terminal(policy, z);
                &&& selected::agrees(opt::on_tape(p, z), source, original)
                &&& scored_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
                    p, index::enrollment_on(enrollment, original), roster, body, fuel, z,
                    real_arms(z), ideal_arms(z), #[trigger] witness(policy, z), bound)
            }),
    ensures forall|policy: app::Policy<Z, Q, V>| app::lawful_on_support(policy, positive_support, allowed)
        ==> #[trigger] index::weighted_bound(tapes, witness, policy, bound),
{
    assert forall|policy: app::Policy<Z, Q, V>| app::lawful_on_support(policy, positive_support, allowed)
        implies #[trigger] index::weighted_bound(tapes, witness, policy, bound) by {
        let conditional = |z: Z| witness(policy, z).row;
        let rows = uniform::reweight(tapes, conditional);
        uniform::keeps_original_weights(tapes, conditional);
        assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0
            implies mix::qualified(rows[i], bound.real_denominator, bound.ideal_denominator, bound.precision) by {
            let (z, weight) = tapes[i];
            assert(rows[i] == (mix::Row { tape: z, weight, ..conditional(z) }));
            assert(positive_support.contains(z));
            assert(host::lawful(policy, z, allowed));
            let trial = witness(policy, z);
            original_trial_from_cuts::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
                base, policy, enrollment, source, original_terminal(policy, z), roster, body, fuel, z,
                real_arms(z), ideal_arms(z), trial, allowed, registry, bound);
        }
        clipped::average_clipped(rows, bound.real_denominator, bound.ideal_denominator, bound.precision);
    }
}

}
