//! Average the enrolled serial V2 application over the original host tapes.
use crate::{auxiliary as aux, branch, gap, host_composition as combined, host_mixture, hybrid,
    mixture as mix, native_scored as native, partial_application as partial, serial_application as app,
    serial_timing as serial, timing_session as timed, typed_application as typed};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, two, workers as w};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_inequality_converse, lemma_mul_is_commutative};
use vstd::prelude::*;

verus! {

use crate::host_mixture::{Attachment, Price, fixed_tape, on_tape, rate_matches};

#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Enrollment<Q, V> {
    pub source: serial::Source<Q, V>,
    pub epoch: nat,
    pub address: nat,
}

pub type Game<B, C, G, K, Q, V, Z> = typed::Experiment<
    serial::Session<B, C, G, K, Q, V>, Z, timed::Action<Q>, timed::Public<V>, aux::Private,
>;

pub open spec fn experiment_on_tape<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tape: Z,
) -> Game<B, C, G, K, Q, V, Z> {
    let fixed = on_tape(p, tape);
    app::experiment::<D, _, _, _, _, _, _, _, _>(fixed, enrollment.source, roster, body,
        enrollment.epoch, enrollment.address, fuel)
}

pub proof fn fixed_enrollment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tape: Z,
)
    ensures ({
        let fixed = on_tape(p, tape);
        let game = experiment_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, tape);
        &&& fixed.native.tape == tape
        &&& game.driver == serial::driver::<D, _, _, _, _, _, _, _, _>(fixed, enrollment.source)
        &&& game.initial.gate.epoch == enrollment.epoch && game.initial.gate.address == enrollment.address
        &&& game.initial.gate.pending.is_none() && game.initial.gate.mode == crate::serial::Mode::Open
        &&& game.policy == p.policy && game.test == p.test && game.roster == roster && game.fuel == fuel
    }),
{
    host_mixture::uses_original_tape(p, tape);
    app::enrolled_experiment::<D, _, _, _, _, _, _, _, _>(on_tape(p, tape), enrollment.source, roster,
        body, enrollment.epoch, enrollment.address, fuel);
}

pub open spec fn attached<N: noise::Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    game: Game<B, C, G, K, Q, V, Z>, tape: Z, value: mix::Rate,
    side: Attachment<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>, bit: bool,
) -> bool {
    &&& fixed_tape(side.arm, tape)
    &&& branch::arm_certificate(side.arm, side.reserve, game.policy, game.test)
    &&& partial::covered_rows::<N, _, _, _, _, _, _, _, _>(game, side.arm, side.cuts, side.covered, bit)
    &&& rate_matches(value, branch::counts(side.arm, side.reserve, game.policy, game.test))
}

pub open spec fn trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, row: mix::Row<Z>,
    real_side: Attachment<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: Attachment<R, Y, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    price: Price, real_denominator: nat, ideal_denominator: nat, precision: nat,
) -> bool {
    let game = experiment_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row.tape);
    let packet = rate::packet::<N, _>(roster, game.driver, game.initial, fuel, price.precision, price.caps);
    let a = branch::counts(real_side.arm, real_side.reserve, p.policy, p.test);
    let b = branch::counts(ideal_side.arm, ideal_side.reserve, p.policy, p.test);
    let budget = gap::numerator(a, b, packet,
        partial::slack(game, real_side.arm, real_side.cuts, real_side.covered),
        partial::slack(game, ideal_side.arm, ideal_side.cuts, ideal_side.covered));
    &&& attached::<N, _, _, _, _, _, _, _, _, _, _>(game, row.tape, row.real, real_side, true)
    &&& attached::<N, _, _, _, _, _, _, _, _, _, _>(game, row.tape, row.ideal, ideal_side, false)
    &&& row.real_scale * row.real.total == real_denominator && row.ideal_scale * row.ideal.total == ideal_denominator
    &&& price.precision > 0
    &&& hybrid::sensitive::qualified::<N, _>(roster, seq![], game.driver, game.initial, fuel,
        price.precision, price.caps)
    &&& precision * budget <= (packet.precision * packet.roster) * (row.allowance * a.total * b.total)
}

proof fn change_precision(k: nat, d: nat, score: int, original: nat, target: nat)
    requires k > 0, (k as int) * score <= original, d * original <= k * target,
    ensures (d as int) * score <= target,
{
    let k = k as int;
    let d = d as int;
    let original = original as int;
    let target = target as int;
    lemma_mul_inequality(k * score, original, d);
    assert(d * (k * score) == k * (d * score)) by(nonlinear_arith);
    assert(d * original <= k * target);
    lemma_mul_is_commutative(k, d * score);
    lemma_mul_is_commutative(k, target);
    lemma_mul_inequality_converse(d * score, target, k);
}

pub proof fn fixed_trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, row: mix::Row<Z>,
    real_side: Attachment<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: Attachment<R, Y, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    price: Price, real_denominator: nat, ideal_denominator: nat, precision: nat,
)
    requires support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
            p, enrollment, roster, body, fuel, row, real_side, ideal_side, price, real_denominator, ideal_denominator, precision),
    ensures mix::qualified(row, real_denominator, ideal_denominator, precision),
{
    let fixed = on_tape(p, row.tape);
    fixed_enrollment::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row.tape);
    let game = experiment_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row.tape);
    app::application::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.source,
        roster, body, enrollment.epoch, enrollment.address, fuel,
        real_side.arm, ideal_side.arm, real_side.cuts, ideal_side.cuts, real_side.covered, ideal_side.covered,
        real_side.reserve, ideal_side.reserve, price.precision, price.caps);
    let packet = rate::packet::<N, _>(roster, game.driver, game.initial, fuel, price.precision, price.caps);
    let a = branch::counts(real_side.arm, real_side.reserve, p.policy, p.test);
    let b = branch::counts(ideal_side.arm, ideal_side.reserve, p.policy, p.test);
    let budget = gap::numerator(a, b, packet,
        partial::slack(game, real_side.arm, real_side.cuts, real_side.covered),
        partial::slack(game, ideal_side.arm, ideal_side.cuts, ideal_side.covered));
    let k = packet.precision * packet.roster;
    let fee = row.allowance * a.total * b.total;
    assert(attached::<N, _, _, _, _, _, _, _, _, _, _>(game, row.tape, row.real, real_side, true));
    assert(attached::<N, _, _, _, _, _, _, _, _, _, _>(game, row.tape, row.ideal, ideal_side, false));
    assert(rate_matches(row.real, a) && rate_matches(row.ideal, b));
    assert(a.total > 0 && b.total > 0);
    assert(row.real.total > 0 && row.ideal.total > 0);
    assert(row.real.ballots <= row.real.total && row.ideal.ballots <= row.ideal.total);
    assert(row.real_scale * row.real.total == real_denominator
        && row.ideal_scale * row.ideal.total == ideal_denominator);
    let diff = mix::signed(row.real.ballots, row.real.total, row.ideal.ballots, row.ideal.total);
    assert(combined::score(a, b) == diff);
    assert(fee == row.allowance * row.real.total * row.ideal.total);
    assert(k > 0) by(nonlinear_arith) requires packet.precision > 0, packet.roster > 0, k == packet.precision * packet.roster;
    change_precision(k, precision, combined::score(a, b), budget, fee);
    assert((k as int) * -combined::score(a, b) == -(k as int) * combined::score(a, b)) by(nonlinear_arith);
    change_precision(k, precision, -combined::score(a, b), budget, fee);
    assert((precision as int) * -diff == -(precision as int) * diff) by(nonlinear_arith);
    assert((precision as int) * diff <= fee && -(precision as int) * diff <= fee);
}

pub proof fn randomized<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tapes: Seq<(Z, nat)>, rows: Seq<mix::Row<Z>>,
    real_side: spec_fn(Z) -> Attachment<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: spec_fn(Z) -> Attachment<R, Y, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    prices: spec_fn(Z) -> Price, real_denominator: nat, ideal_denominator: nat, precision: nat,
)
    requires support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        real_denominator > 0, ideal_denominator > 0, precision > 0, mix::weight(rows) > 0,
        mix::tape_law(rows) == tapes,
        forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0 ==> ({
            let row = rows[i];
            trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row,
                real_side(row.tape), ideal_side(row.tape), prices(row.tape), real_denominator, ideal_denominator, precision)
        }),
    ensures ({
        let mass = mix::weight(rows);
        let real_total = real_denominator * mass;
        let ideal_total = ideal_denominator * mass;
        let difference = mix::signed(mix::real(rows), real_total, mix::ideal(rows), ideal_total);
        let bound = real_denominator * ideal_denominator * mass * mix::allowances(rows);
        &&& (precision as int) * difference <= bound
        &&& -(precision as int) * difference <= bound
    }),
{
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0
        implies mix::qualified(rows[i], real_denominator, ideal_denominator, precision) by {
        let row = rows[i];
        fixed_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row,
            real_side(row.tape), ideal_side(row.tape), prices(row.tape), real_denominator, ideal_denominator, precision);
    }
    mix::average(rows, real_denominator, ideal_denominator, precision);
    let weight = mix::weight(rows);
    let mass = weight as int;
    let a = real_denominator as int;
    let b = ideal_denominator as int;
    let l = mix::real(rows) as int;
    let r = mix::ideal(rows) as int;
    let d = precision as int;
    let diff = l * b - r * a;
    let budget = (real_denominator * ideal_denominator * mix::allowances(rows)) as int;
    lemma_mul_inequality(d * diff, budget, mass);
    lemma_mul_inequality(-d * diff, budget, mass);
    assert(l * (b * mass) - r * (a * mass) == diff * mass)
        by(nonlinear_arith) requires diff == l * b - r * a;
    assert(d * (diff * mass) == (d * diff) * mass && -d * (diff * mass) == (-d * diff) * mass)
        by(nonlinear_arith);
    let common = (real_denominator * ideal_denominator) as int;
    let saved = mix::allowances(rows) as int;
    assert(budget * mass == (common * mass) * saved)
        by(nonlinear_arith) requires budget == common * saved;
    assert(budget * mass == (real_denominator * ideal_denominator * weight * mix::allowances(rows)) as int);
}

pub proof fn uniform_allowance<Z>(rows: Seq<mix::Row<Z>>, allowance: nat)
    requires forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0
        ==> rows[i].allowance <= allowance,
    ensures mix::allowances(rows) <= mix::weight(rows) * allowance,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        let last = rows.last();
        assert forall|i: int| 0 <= i < prefix.len() && (#[trigger] prefix[i]).weight > 0
            implies prefix[i].allowance <= allowance by { assert(prefix[i] == rows[i]); }
        uniform_allowance(prefix, allowance);
        assert(last == rows[rows.len() - 1]);
        if last.weight > 0 {
            lemma_mul_inequality(last.allowance as int, allowance as int, last.weight as int);
            lemma_mul_is_commutative(last.allowance as int, last.weight as int);
            lemma_mul_is_commutative(allowance as int, last.weight as int);
        } else {
            assert(last.weight * last.allowance == 0 && last.weight * allowance == 0) by(nonlinear_arith)
                requires last.weight == 0;
        }
        assert(mix::allowances(rows) == mix::allowances(prefix) + last.weight * last.allowance);
        assert(mix::weight(rows) == mix::weight(prefix) + last.weight);
        assert(mix::weight(rows) * allowance == mix::weight(prefix) * allowance + last.weight * allowance)
            by(nonlinear_arith) requires mix::weight(rows) == mix::weight(prefix) + last.weight;
    } else {
        assert(mix::allowances(rows) == 0 && mix::weight(rows) == 0);
    }
}

} // verus!
