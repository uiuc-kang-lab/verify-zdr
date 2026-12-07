//! Price the all-policy optional application with qualified original paired ballots.
use super as all_app;
use crate::{ballot_application, envelope as host, gap, host_composition as combined, hybrid,
    mixture as mix, native_scored as native, optional_host_mixture as opt, serial_timing as serial,
    soundness, timing_session as timed, uniform};
use crate::hybrid::ballots;
use confined_boundary::{effects::Hash, finite_oracle as f, noise_nk::Primitives};
use roster::{noise, support};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_inequality_converse, lemma_mul_is_commutative};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(Y)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Trial<X, Y, S, M, I, Z, Q, V> {
    pub real_cuts: all_app::PacketCuts<X, S, M, Q, V>,
    pub ideal_cuts: all_app::PacketCuts<Y, S, I, Q, V>,
    pub row: mix::Row<Z>,
    pub packet_precision: nat,
    pub masses: ballots::Masses,
}

pub open spec fn native_trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tape: Z,
    real_side: all_app::Original<L, X, M, Z, Q, V>, ideal_side: all_app::Original<R, Y, I, Z, Q, V>,
    witness: Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>, bound: all_app::Limit,
) -> bool {
    let fixed = opt::on_tape(p, tape);
    let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, tape);
    let l = all_app::side(real_side, witness.real_cuts);
    let r = all_app::side(ideal_side, witness.ideal_cuts);
    let row = witness.row;
    let packet = ballots::packet::<N, _>(roster, game.driver, game.initial, fuel, witness.packet_precision, witness.masses);
    let a = opt::counts(p, roster, l);
    let b = opt::counts(p, roster, r);
    let audit = soundness::measured(roster, l, r, real_side.source, ideal_side.source);
    &&& all_app::packet_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game,
        real_side, witness.real_cuts, true)
    &&& all_app::packet_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game,
        ideal_side, witness.ideal_cuts, false)
    &&& row.tape == tape && row.allowance <= bound.allowance
    &&& opt::recorded(row.real, a) && opt::recorded(row.ideal, b)
    &&& row.real_scale * row.real.total == bound.real_denominator
    &&& row.ideal_scale * row.ideal.total == bound.ideal_denominator
    &&& witness.packet_precision > 0
    &&& ballots::qualified::<N, _>(roster, seq![], game.driver, game.initial, fuel, witness.masses)
    &&& bound.precision * uniform::compact_budget(a, b, packet, audit)
        <= (packet.precision * packet.roster) * (row.allowance * a.total * b.total)
}

proof fn normalize(k: nat, precision: nat, score: int, cost: nat, cap: nat)
    requires k > 0, (k as int) * score <= cost, precision * cost <= k * cap,
    ensures (precision as int) * score <= cap,
{
    let k = k as int;
    let d = precision as int;
    let scaled = d * score;
    lemma_mul_inequality(k * score, cost as int, d);
    lemma_mul_is_commutative(cost as int, d);
    assert((k * score) * d == scaled * k) by(nonlinear_arith)
        requires scaled == d * score;
    lemma_mul_is_commutative(k, cap as int);
    lemma_mul_inequality_converse(scaled, cap as int, k);
}

proof fn qualify_rates<Z>(row: mix::Row<Z>, a: combined::Counts, b: combined::Counts,
    bound: all_app::Limit, packet: combined::Packet, audit: uniform::Audit,
    exact_real: nat, exact_ideal: nat,
)
    requires opt::recorded(row.real, a), opt::recorded(row.ideal, b),
        row.real_scale * row.real.total == bound.real_denominator,
        row.ideal_scale * row.ideal.total == bound.ideal_denominator,
        a.retained <= a.total, b.retained <= b.total,
        audit.retained_real <= a.retained, audit.retained_ideal <= b.retained,
        exact_real <= audit.uncovered_real, exact_ideal <= audit.uncovered_ideal,
        packet.precision > 0, packet.roster > 0,
        (packet.precision * packet.roster) as int * combined::score(a, b)
            <= gap::numerator(a, b, packet, exact_real, exact_ideal),
        -(packet.precision * packet.roster) as int * combined::score(a, b)
            <= gap::numerator(a, b, packet, exact_real, exact_ideal),
        bound.precision * uniform::compact_budget(a, b, packet, audit)
            <= (packet.precision * packet.roster) * (row.allowance * a.total * b.total),
    ensures mix::qualified(row, bound.real_denominator, bound.ideal_denominator, bound.precision),
{
    uniform::compact_budget_is_conservative(a, b, packet, exact_real, exact_ideal, audit);
    let k = packet.precision * packet.roster;
    let fee = row.allowance * a.total * b.total;
    let cost = uniform::compact_budget(a, b, packet, audit);
    let s = combined::score(a, b);
    assert(k > 0) by(nonlinear_arith) requires packet.precision > 0, packet.roster > 0, k == packet.precision * packet.roster;
    assert((k as int) * -s == -(k as int) * s) by(nonlinear_arith);
    normalize(k, bound.precision, s, cost, fee);
    normalize(k, bound.precision, -s, cost, fee);
    assert((bound.precision as int) * -s == -(bound.precision as int) * s) by(nonlinear_arith);
}

pub proof fn original_trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tape: Z,
    real_side: all_app::Original<L, X, M, Z, Q, V>, ideal_side: all_app::Original<R, Y, I, Z, Q, V>,
    witness: Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: all_app::Registry<Q, V>, bound: all_app::Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0,
        all_app::rooted(real_side, roster, tape, allowed, registry),
        all_app::rooted(ideal_side, roster, tape, allowed, registry),
        host::lawful(p.policy, tape, allowed),
        native_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
            tape, real_side, ideal_side, witness, bound),
    ensures mix::qualified(witness.row, bound.real_denominator, bound.ideal_denominator, bound.precision),
        witness.row.tape == tape, witness.row.allowance <= bound.allowance,
{
    let fixed = opt::on_tape(p, tape);
    let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, tape);
    let l = all_app::side(real_side, witness.real_cuts);
    let r = all_app::side(ideal_side, witness.ideal_cuts);
    all_app::qualify_side::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game,
        real_side, witness.real_cuts, allowed, registry, tape, true);
    all_app::qualify_side::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game,
        ideal_side, witness.ideal_cuts, allowed, registry, tape, false);
    soundness::checked_side::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game,
        l, real_side.source, allowed, tape, true);
    soundness::checked_side::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game,
        r, ideal_side.source, allowed, tape, false);
    ballot_application::application::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
        fixed, enrollment.boundary, enrollment.returned, enrollment.terminal, roster, body,
        enrollment.epoch, enrollment.address, fuel, l.arm, r.arm, l.cuts, r.cuts, witness.packet_precision, witness.masses);
    let a = opt::counts(p, roster, l);
    let b = opt::counts(p, roster, r);
    let packet = ballots::packet::<N, _>(roster, game.driver, game.initial, fuel, witness.packet_precision, witness.masses);
    let audit = soundness::measured(roster, l, r, real_side.source, ideal_side.source);
    let exact_real = opt::side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, l, true);
    let exact_ideal = opt::side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, r, false);
    qualify_rates(witness.row, a, b, bound, packet, audit, exact_real, exact_ideal);
}

proof fn cap_allowances<Z>(rows: Seq<mix::Row<Z>>, limit: nat)
    requires forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0 ==> rows[i].allowance <= limit,
    ensures mix::allowances(rows) <= mix::weight(rows) * limit,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        let row = rows.last();
        assert forall|i: int| 0 <= i < prefix.len() && (#[trigger] prefix[i]).weight > 0 implies
            prefix[i].allowance <= limit by { assert(prefix[i] == rows[i]); }
        cap_allowances(prefix, limit);
        assert(row == rows[rows.len() - 1]);
        assert(row.weight * row.allowance <= row.weight * limit) by(nonlinear_arith)
            requires row.weight == 0 || row.allowance <= limit;
        assert(mix::weight(rows) * limit == mix::weight(prefix) * limit + row.weight * limit)
            by(nonlinear_arith) requires mix::weight(rows) == mix::weight(prefix) + row.weight;
    } else {
        assert(mix::weight(rows) * limit == 0) by(nonlinear_arith) requires mix::weight(rows) == 0;
    }
}

proof fn average_original<Z>(tapes: f::Law<Z>, conditional: spec_fn(Z) -> mix::Row<Z>,
    qualified_support: Set<Z>, bound: all_app::Limit,
)
    requires f::weight(tapes) > 0, bound.real_denominator > 0, bound.ideal_denominator > 0, bound.precision > 0,
        forall|i: int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> qualified_support.contains(tapes[i].0),
        forall|z: Z| #[trigger] qualified_support.contains(z) ==> ({
            let row = conditional(z);
            &&& row.tape == z && row.allowance <= bound.allowance
            &&& mix::qualified(row, bound.real_denominator, bound.ideal_denominator, bound.precision)
        }),
    ensures all_app::bounds(tapes, conditional, bound),
{
    let rows = uniform::reweight(tapes, conditional);
    uniform::keeps_original_weights(tapes, conditional);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0 implies
        rows[i].allowance <= bound.allowance
        && mix::qualified(rows[i], bound.real_denominator, bound.ideal_denominator, bound.precision) by {
        let (z, w) = tapes[i];
        assert(qualified_support.contains(z));
        assert(rows[i] == (mix::Row { weight: w, ..conditional(z) }));
    }
    let a = bound.real_denominator;
    let b = bound.ideal_denominator;
    let d = bound.precision;
    let mass = f::weight(tapes);
    mix::average(rows, a, b, d);
    cap_allowances(rows, bound.allowance);
    let unnormalized = mix::signed(mix::real(rows), a, mix::ideal(rows), b);
    let normalized = mix::signed(mix::real(rows), a * mass, mix::ideal(rows), b * mass);
    let ceiling = (a * b) * mix::allowances(rows);
    let whole = (a * b) * (mass * bound.allowance);
    let left = mix::real(rows) as int;
    let right = mix::ideal(rows) as int;
    assert(normalized == unnormalized * (mass as int)) by(nonlinear_arith)
        requires normalized == left * ((b as int) * (mass as int)) - right * ((a as int) * (mass as int)),
            unnormalized == left * (b as int) - right * (a as int);
    lemma_mul_inequality(mix::allowances(rows) as int, (mass * bound.allowance) as int, (a * b) as int);
    lemma_mul_is_commutative(mix::allowances(rows) as int, (a * b) as int);
    lemma_mul_is_commutative((mass * bound.allowance) as int, (a * b) as int);
    assert(ceiling <= whole);
    lemma_mul_inequality((d as int) * unnormalized, whole as int, mass as int);
    lemma_mul_inequality(-(d as int) * unnormalized, whole as int, mass as int);
    assert((d as int) * normalized == ((d as int) * unnormalized) * (mass as int)
        && -(d as int) * normalized == (-(d as int) * unnormalized) * (mass as int)) by(nonlinear_arith)
        requires normalized == unnormalized * (mass as int);
    assert(whole * mass == ((a * mass) * (b * mass)) * bound.allowance) by(nonlinear_arith)
        requires whole == (a * b) * (mass * bound.allowance);
}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, policy: all_app::Policy<Z, Q, V>,
    enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>,
    fuel: nat, tapes: f::Law<Z>, qualified_support: Set<Z>,
    real_side: spec_fn(Z) -> all_app::Original<L, X, M, Z, Q, V>,
    ideal_side: spec_fn(Z) -> all_app::Original<R, Y, I, Z, Q, V>,
    witness: spec_fn(Z) -> Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: all_app::Registry<Q, V>, bound: all_app::Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, f::weight(tapes) > 0,
        bound.real_denominator > 0, bound.ideal_denominator > 0, bound.precision > 0,
        forall|i: int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> qualified_support.contains(tapes[i].0),
        forall|z: Z| #[trigger] qualified_support.contains(z) ==> ({
            &&& all_app::rooted(real_side(z), roster, z, allowed, registry)
            &&& all_app::rooted(ideal_side(z), roster, z, allowed, registry)
            &&& host::lawful(policy, z, allowed)
            &&& native_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(all_app::on_policy(base, policy),
                enrollment, roster, body, fuel, z, real_side(z), ideal_side(z), witness(z), bound)
        }),
    ensures all_app::bounds(tapes, |z: Z| witness(z).row, bound),
{
    let p = all_app::on_policy(base, policy);
    all_app::original_policy_and_test(base, policy);
    let conditional = |z: Z| witness(z).row;
    assert forall|z: Z| #[trigger] qualified_support.contains(z) implies ({
        let row = conditional(z);
        &&& row.tape == z && row.allowance <= bound.allowance
        &&& mix::qualified(row, bound.real_denominator, bound.ideal_denominator, bound.precision)
    }) by {
        original_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
            z, real_side(z), ideal_side(z), witness(z), allowed, registry, bound);
    }
    average_original(tapes, conditional, qualified_support, bound);
}


pub open spec fn class_bound<X, Y, S, M, I, Z, Q, V>(tapes: f::Law<Z>,
    witness: spec_fn(all_app::Policy<Z, Q, V>, Z) -> Trial<X, Y, S, M, I, Z, Q, V>,
    policy: all_app::Policy<Z, Q, V>, bound: all_app::Limit,
) -> bool {
    all_app::bounds(tapes, |z: Z| witness(policy, z).row, bound)
}

pub proof fn across_class<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, admitted: spec_fn(all_app::Policy<Z, Q, V>) -> bool,
    enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>,
    fuel: nat, tapes: f::Law<Z>, qualified_support: Set<Z>,
    real_side: spec_fn(Z) -> all_app::Original<L, X, M, Z, Q, V>,
    ideal_side: spec_fn(Z) -> all_app::Original<R, Y, I, Z, Q, V>,
    witness: spec_fn(all_app::Policy<Z, Q, V>, Z) -> Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: all_app::Registry<Q, V>, bound: all_app::Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, f::weight(tapes) > 0,
        bound.real_denominator > 0, bound.ideal_denominator > 0, bound.precision > 0,
        forall|i: int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> qualified_support.contains(tapes[i].0),
        forall|z: Z| #[trigger] qualified_support.contains(z) ==> all_app::rooted(real_side(z), roster, z, allowed, registry)
            && all_app::rooted(ideal_side(z), roster, z, allowed, registry),
        forall|policy: all_app::Policy<Z, Q, V>, z: Z| admitted(policy) && host::lawful(policy, z, allowed)
            && qualified_support.contains(z) ==>
            native_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(all_app::on_policy(base, policy),
                enrollment, roster, body, fuel, z, real_side(z), ideal_side(z), #[trigger] witness(policy, z), bound),
    ensures forall|policy: all_app::Policy<Z, Q, V>|
        admitted(policy) && all_app::lawful_on_support(policy, qualified_support, allowed)
        ==> #[trigger] class_bound(tapes, witness, policy, bound),
{
    assert forall|policy: all_app::Policy<Z, Q, V>|
        admitted(policy) && all_app::lawful_on_support(policy, qualified_support, allowed)
        implies #[trigger] class_bound(tapes, witness, policy, bound) by {
        let qualified = |z: Z| witness(policy, z);
        assert forall|z: Z| #[trigger] qualified_support.contains(z) implies ({
            &&& all_app::rooted(real_side(z), roster, z, allowed, registry)
            &&& all_app::rooted(ideal_side(z), roster, z, allowed, registry)
            &&& host::lawful(policy, z, allowed)
            &&& native_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(all_app::on_policy(base, policy),
                enrollment, roster, body, fuel, z, real_side(z), ideal_side(z), qualified(z), bound)
        }) by {
            assert(host::lawful(policy, z, allowed));
            assert(qualified(z) == witness(policy, z));
        }
        application::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(base, policy, enrollment, roster, body,
            fuel, tapes, qualified_support, real_side, ideal_side, qualified, allowed, registry, bound);
        let actual = |z: Z| qualified(z).row;
        let original = |z: Z| witness(policy, z).row;
        assert(actual =~= original);
        assert(all_app::bounds(tapes, original, bound));
    }
}

} // verus!
