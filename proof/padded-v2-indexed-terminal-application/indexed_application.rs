//! Apply the original same-row ballot bound to one action-indexed terminal source.
use crate::{adaptive_law as law, all_policy_application as app, clipped, envelope as host, hybrid,
    mixture as mix, native_scored as native, optional_host_mixture as opt, prepending_terminal as terminal,
    selected_source as selected, serial_timing as serial, soundness, timing_session as timed, uniform};
use crate::all_policy_application::same_row;
use crate::optional_application as optional;
use confined_boundary::{effects::Hash, finite_oracle as f, noise_nk::Primitives};
use roster::{noise, support};
use vstd::prelude::*;

verus! {

pub open spec fn enrollment_on<Q, V>(enrollment: opt::Enrollment<Q, V>, terminal: terminal::Source<Q, V>)
    -> opt::Enrollment<Q, V>
{
    opt::Enrollment { terminal, ..enrollment }
}

proof fn same_admissible<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, source: selected::Source<Q, V>,
    original: terminal::Source<Q, V>, s: serial::Session<B, C, G, K, Q, V>,
)
    requires terminal::fresh(s) ==> original(s.gate, host::host_view(s.timed.journal))
        == selected::selected(p, source)(s.gate, host::host_view(s.timed.journal)),
    ensures terminal::coverage_admissible::<D, _, _, _, _, _, _, _, _>(p, original, s)
        == terminal::coverage_admissible::<D, _, _, _, _, _, _, _, _>(p, selected::selected(p, source), s),
{
    selected::same_plan::<D, _, _, _, _, _, _, _, _>(p, source, original, s);
}

proof fn same_covered<N: noise::Primitives, D: Hash, P: Primitives, X, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, source: selected::Source<Q, V>,
    original: terminal::Source<Q, V>, game: optional::Game<B, C, G, K, Q, V, Z>,
    claimed: spec_fn((roster::workers::Rows, X)) -> bool, bit: bool,
)
    requires selected::agrees(p, source, original),
    ensures optional::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, original, game, claimed, bit)
        =~= optional::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(
            p, selected::selected(p, source), game, claimed, bit),
{
    let replacement = selected::selected(p, source);
    assert forall|s: serial::Session<B, C, G, K, Q, V>|
        #[trigger] terminal::coverage_admissible::<D, _, _, _, _, _, _, _, _>(p, original, s)
        == terminal::coverage_admissible::<D, _, _, _, _, _, _, _, _>(p, replacement, s) by {
        same_admissible::<D, _, _, _, _, _, _, _, _>(p, source, original, s);
    }
    let actual = optional::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(
        p, original, game, claimed, bit);
    let indexed = optional::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(
        p, replacement, game, claimed, bit);
    assert forall|row: (roster::workers::Rows, X)| #[trigger] actual(row) == indexed(row) by {
        reveal(optional::terminal_covered);
    }
}

proof fn transport_packet<N: noise::Primitives, D: Hash, P: Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, source: selected::Source<Q, V>,
    enrollment: opt::Enrollment<Q, V>, game: optional::Game<B, C, G, K, Q, V, Z>,
    original: app::Original<L, X, M, Z, Q, V>,
    cuts: app::PacketCuts<X, serial::Session<B, C, G, K, Q, V>, M, Q, V>, bit: bool,
)
    requires selected::agrees(p, source, enrollment.terminal),
        app::packet_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
            p, enrollment, game, original, cuts, bit),
    ensures app::packet_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
        p, enrollment_on(enrollment, selected::selected(p, source)), game, original, cuts, bit),
{
    same_covered::<N, D, _, _, _, _, _, _, _, _, _>(p, source, enrollment.terminal, game, cuts.claimed, bit);
}

pub proof fn original_trial_on_tape<
    N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z,
>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, source: selected::Source<Q, V>,
    enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>,
    fuel: nat, tape: Z, real_side: app::Original<L, X, M, Z, Q, V>, ideal_side: app::Original<R, Y, I, Z, Q, V>,
    witness: same_row::Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: app::Registry<Q, V>, bound: app::Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, host::lawful(p.policy, tape, allowed),
        app::rooted(real_side, roster, tape, allowed, registry), app::rooted(ideal_side, roster, tape, allowed, registry),
        selected::agrees(opt::on_tape(p, tape), source, enrollment.terminal),
        same_row::native_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
            p, enrollment, roster, body, fuel, tape, real_side, ideal_side, witness, bound),
    ensures ({
        let indexed = enrollment_on(enrollment, selected::selected(opt::on_tape(p, tape), source));
        &&& opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, tape)
            =~= opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, indexed, roster, body, fuel, tape)
        &&& mix::qualified(witness.row, bound.real_denominator, bound.ideal_denominator, bound.precision)
        &&& witness.row.tape == tape && witness.row.allowance <= bound.allowance
    }),
{
    let fixed = opt::on_tape(p, tape);
    let indexed = enrollment_on(enrollment, selected::selected(fixed, source));
    let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, tape);
    selected::same_experiment::<D, _, _, _, _, _, _, _, _>(fixed, enrollment.boundary, enrollment.returned,
        source, enrollment.terminal, roster, body, enrollment.epoch, enrollment.address, fuel);
    assert(game =~= opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, indexed, roster, body, fuel, tape));
    transport_packet::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
        fixed, source, enrollment, game, real_side, witness.real_cuts, true);
    transport_packet::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
        fixed, source, enrollment, game, ideal_side, witness.ideal_cuts, false);
    same_row::original_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
        p, indexed, roster, body, fuel, tape, real_side, ideal_side, witness, allowed, registry, bound);
}

pub open spec fn weighted_bound<X, Y, S, M, I, Z, Q, V>(
    tapes: f::Law<Z>,
    witness: spec_fn(app::Policy<Z, Q, V>, Z) -> same_row::Trial<X, Y, S, M, I, Z, Q, V>,
    policy: app::Policy<Z, Q, V>, bound: app::Limit,
) -> bool {
    let rows = uniform::reweight(tapes, |z: Z| witness(policy, z).row);
    let a = bound.real_denominator;
    let b = bound.ideal_denominator;
    let d = bound.precision;
    let s = mix::signed(mix::real(rows), a, mix::ideal(rows), b);
    let fee = law::sum(rows, |r: mix::Row<Z>| r.weight * clipped::clip(r, d).allowance);
    &&& mix::tape_law(rows) == tapes && mix::weight(rows) == f::weight(tapes)
    &&& (d as int) * s <= (a * b) * fee && -(d as int) * s <= (a * b) * fee
}

proof fn original_tape_in_support<Z>(tapes: f::Law<Z>, support: Set<Z>, i: int)
    requires 0 <= i < tapes.len(), tapes[i].1 > 0,
        forall|j: int| 0 <= j < tapes.len() && (#[trigger] tapes[j]).1 > 0 ==> support.contains(tapes[j].0),
    ensures support.contains(tapes[i].0),
{}

pub proof fn across_lawful_policies<
    N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z,
>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>,
    source: selected::Source<Q, V>,
    actual_terminal: spec_fn(app::Policy<Z, Q, V>, Z) -> terminal::Source<Q, V>,
    roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>, fuel: nat,
    tapes: f::Law<Z>, positive_support: Set<Z>,
    real_side: spec_fn(Z) -> app::Original<L, X, M, Z, Q, V>,
    ideal_side: spec_fn(Z) -> app::Original<R, Y, I, Z, Q, V>,
    witness: spec_fn(app::Policy<Z, Q, V>, Z) -> same_row::Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: app::Registry<Q, V>, bound: app::Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, f::weight(tapes) > 0,
        bound.real_denominator > 0, bound.ideal_denominator > 0, bound.precision > 0,
        forall|i: int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> positive_support.contains(tapes[i].0),
        forall|z: Z| #[trigger] positive_support.contains(z) ==> exists|i: int|
            0 <= i < tapes.len() && (#[trigger] tapes[i]).0 == z && tapes[i].1 > 0,
        forall|z: Z| #[trigger] positive_support.contains(z) ==>
            app::rooted(real_side(z), roster, z, allowed, registry) && app::rooted(ideal_side(z), roster, z, allowed, registry),
        forall|policy: app::Policy<Z, Q, V>, z: Z| positive_support.contains(z) && host::lawful(policy, z, allowed)
            ==> ({
                let p = app::on_policy(base, policy);
                let original = actual_terminal(policy, z);
                &&& selected::agrees(opt::on_tape(p, z), source, original)
                &&& same_row::native_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
                    p, enrollment_on(enrollment, original), roster, body, fuel, z, real_side(z), ideal_side(z),
                    #[trigger] witness(policy, z), bound)
            }),
    ensures forall|policy: app::Policy<Z, Q, V>| app::lawful_on_support(policy, positive_support, allowed)
        ==> #[trigger] weighted_bound(tapes, witness, policy, bound),
{
    assert forall|policy: app::Policy<Z, Q, V>| app::lawful_on_support(policy, positive_support, allowed)
        implies #[trigger] weighted_bound(tapes, witness, policy, bound) by {
        let p = app::on_policy(base, policy);
        app::original_policy_and_test(base, policy);
        let conditional = |z: Z| witness(policy, z).row;
        let rows = uniform::reweight(tapes, conditional);
        uniform::keeps_original_weights(tapes, conditional);
        assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0
            implies mix::qualified(rows[i], bound.real_denominator, bound.ideal_denominator, bound.precision) by {
            let (z, weight) = tapes[i];
            assert(rows[i] == (mix::Row { tape: z, weight, ..conditional(z) }));
            original_tape_in_support(tapes, positive_support, i);
            assert(host::lawful(policy, z, allowed));
            let trial = witness(policy, z);
            original_trial_on_tape::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
                p, source, enrollment_on(enrollment, actual_terminal(policy, z)), roster, body, fuel, z,
                real_side(z), ideal_side(z), trial, allowed, registry, bound);
        }
        clipped::average_clipped(rows, bound.real_denominator, bound.ideal_denominator, bound.precision);
    }
}

}
