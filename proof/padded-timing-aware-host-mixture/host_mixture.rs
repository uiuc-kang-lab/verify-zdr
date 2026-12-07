//! Average the certified timing-aware application using the original host tape law.
use crate::{branch, envelope as host, gap, host_composition as combined, hybrid, mixture as mix,
    native_scored as native, partial_application as partial, scored, timing_application as app,
    timing_session as timed};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, two, workers as w};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_inequality_converse, lemma_mul_is_commutative};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Attachment<L, X, M, S, Z, Q, V> {
    pub arm: app::Arm<L, M, Z, Q, V>,
    pub cuts: app::ArmCuts<X, L, M, S, Z, Q, V>,
    pub covered: spec_fn((w::Rows, X)) -> bool,
    pub reserve: app::Reserve<L, M, Q, V>,
}

pub struct Price {
    pub precision: nat,
    pub caps: Seq<nat>,
}

pub open spec fn on_tape<P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, tape: Z,
) -> timed::Setup<P, B, C, G, K, Q, V, Z> {
    timed::Setup { native: scored::Setup { tape, ..p.native }, ..p }
}

pub proof fn uses_original_tape<P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, tape: Z,
)
    ensures on_tape(p, tape).native.tape == tape,
        on_tape(p, tape).policy == p.policy,
        on_tape(p, tape).test == p.test,
        on_tape(p, tape).native.raw == p.native.raw,
        on_tape(p, tape).native.authority == p.native.authority,
{}

pub open spec fn fixed_tape<L, M, Z, Q, V>(arm: app::Arm<L, M, Z, Q, V>, tape: Z) -> bool {
    forall|i: int| 0 <= i < arm.starts.len() && (#[trigger] arm.starts[i]).weight > 0
        ==> arm.starts[i].tape == tape
}

pub open spec fn rate_matches(value: mix::Rate, counts: combined::Counts) -> bool {
    &&& value.total == counts.total
    &&& value.ballots == counts.deployment
    &&& value.ballots <= value.total
}

pub open spec fn attached<N: noise::Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    game: app::Game<B, C, G, K, Q, V, Z>, tape: Z, value: mix::Rate,
    side: Attachment<L, X, M, timed::Session<B, C, G, K, Q, V>, Z, Q, V>, bit: bool,
) -> bool {
    &&& fixed_tape(side.arm, tape)
    &&& branch::arm_certificate(side.arm, side.reserve, game.policy, game.test)
    &&& app::covers::<N, _, _, _, _, _, _, _, _, _, _>(game, side.arm, side.cuts, side.covered, bit)
    &&& rate_matches(value, branch::counts(side.arm, side.reserve, game.policy, game.test))
}

pub open spec fn trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, row: mix::Row<Z>,
    real_side: Attachment<L, X, M, timed::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: Attachment<R, Y, I, timed::Session<B, C, G, K, Q, V>, Z, Q, V>,
    price: Price, real_denominator: nat, ideal_denominator: nat, precision: nat,
) -> bool {
    let fixed = on_tape(p, row.tape);
    let game = timed::experiment::<D, _, _, _, _, _, _, _, _>(fixed, roster, body, fuel);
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
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, row: mix::Row<Z>,
    real_side: Attachment<L, X, M, timed::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: Attachment<R, Y, I, timed::Session<B, C, G, K, Q, V>, Z, Q, V>,
    price: Price, real_denominator: nat, ideal_denominator: nat, precision: nat,
)
    requires support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
            p, roster, body, fuel, row, real_side, ideal_side, price, real_denominator, ideal_denominator, precision),
    ensures mix::qualified(row, real_denominator, ideal_denominator, precision),
{
    let fixed = on_tape(p, row.tape);
    uses_original_tape(p, row.tape);
    let game = timed::experiment::<D, _, _, _, _, _, _, _, _>(fixed, roster, body, fuel);
    app::application::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(fixed, roster, body, fuel,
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
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tapes: Seq<(Z, nat)>, rows: Seq<mix::Row<Z>>,
    real_side: spec_fn(Z) -> Attachment<L, X, M, timed::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: spec_fn(Z) -> Attachment<R, Y, I, timed::Session<B, C, G, K, Q, V>, Z, Q, V>,
    prices: spec_fn(Z) -> Price, real_denominator: nat, ideal_denominator: nat, precision: nat,
)
    requires support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        real_denominator > 0, ideal_denominator > 0, precision > 0, mix::weight(rows) > 0,
        mix::tape_law(rows) == tapes,
        forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0 ==> ({
            let row = rows[i];
            trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, roster, body, fuel, row,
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
        fixed_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, roster, body, fuel, row,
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

} // verus!
