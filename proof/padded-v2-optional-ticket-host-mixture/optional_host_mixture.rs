//! Average both optional-ticket V2 arms over a common original host tape law.
use crate::{direct_receive as direct, gap, host_composition as combined, hybrid, mixture as mix,
    native_scored as native, optional_application as app, optional_arm as arm, population as pop,
    prepending_terminal as stop, raw_application as raw, scored, serial_timing as serial, timing_session as timed};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, two};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_inequality_converse, lemma_mul_is_commutative};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Enrollment<Q, V> {
    pub boundary: serial::Source<Q, V>,
    pub returned: direct::Source<Q, V>,
    pub terminal: stop::Source<Q, V>,
    pub epoch: nat,
    pub address: nat,
}

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Side<L, X, M, S, Z, Q, V> {
    pub arm: app::Arm<L, M, Q, V>,
    pub cuts: app::Attachment<X, L, M, S, Z, Q, V>,
}

pub struct Price { pub precision: nat, pub caps: Seq<nat> }

pub open spec fn on_tape<P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, tape: Z,
) -> timed::Setup<P, B, C, G, K, Q, V, Z> {
    let native = scored::Setup { tape, ..p.native };
    timed::Setup { native, ..p }
}

pub proof fn preserves_tape<P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, tape: Z,
)
    ensures on_tape(p, tape).native.tape == tape, on_tape(p, tape).native.raw == p.native.raw,
        on_tape(p, tape).policy == p.policy, on_tape(p, tape).test == p.test,
        on_tape(p, tape).native.authority == p.native.authority,
{}

pub open spec fn game_on_tape<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tape: Z,
) -> app::Game<B, C, G, K, Q, V, Z> {
    stop::experiment::<D, _, _, _, _, _, _, _, _>(on_tape(p, tape), enrollment.boundary, enrollment.returned,
        enrollment.terminal, roster, body, enrollment.epoch, enrollment.address, fuel)
}

pub open spec fn fixed_tape<L, X, M, S, Z, Q, V>(side: Side<L, X, M, S, Z, Q, V>, roster: hybrid::Roster, tape: Z) -> bool {
    let rows = raw::paired(pop::rows(hybrid::laws(roster)), side.cuts.kernel);
    forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0
        ==> (side.cuts.map)(rows[i].0).2 == tape
}

pub proof fn keeps_original_attachment_tape<L, X, M, S, Z, Q, V>(
    side: Side<L, X, M, S, Z, Q, V>, roster: hybrid::Roster, tape: Z, index: int,
)
    requires fixed_tape(side, roster, tape), ({
        let rows = raw::paired(pop::rows(hybrid::laws(roster)), side.cuts.kernel);
        0 <= index < rows.len() && rows[index].1 > 0
    }),
    ensures ({
        let rows = raw::paired(pop::rows(hybrid::laws(roster)), side.cuts.kernel);
        (side.cuts.map)(rows[index].0).2 == tape
    }),
{}

pub open spec fn counts<P: Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, roster: hybrid::Roster,
    side: Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
) -> combined::Counts {
    let rows = raw::paired(pop::rows(hybrid::laws(roster)), side.cuts.kernel);
    arm::counts(side.arm, rows, side.cuts.map, p.policy, p.test)
}

pub open spec fn side_allowance<N: noise::Primitives, D: Hash, P: Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    fixed: timed::Setup<P, B, C, G, K, Q, V, Z>, terminal: stop::Source<Q, V>,
    game: app::Game<B, C, G, K, Q, V, Z>,
    side: Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>, bit: bool,
) -> nat {
    let rows = raw::paired(pop::rows(hybrid::laws(game.roster)), side.cuts.kernel);
    let legal = app::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(fixed, terminal, game, side.cuts.claimed, bit);
    arm::allowance(rows, legal, side.arm.width, side.arm.depth, support::mass(hybrid::laws(game.roster)))
}

pub open spec fn recorded(value: mix::Rate, counts: combined::Counts) -> bool {
    0 < value.total && value.total == counts.total && value.ballots == counts.deployment && value.ballots <= value.total
}

pub open spec fn trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, row: mix::Row<Z>,
    real_side: Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: Side<R, Y, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    price: Price, real_denominator: nat, ideal_denominator: nat, precision: nat,
) -> bool {
    let fixed = on_tape(p, row.tape);
    let game = game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row.tape);
    let packet = rate::packet::<N, _>(roster, game.driver, game.initial, fuel, price.precision, price.caps);
    let a = counts(p, roster, real_side);
    let b = counts(p, roster, ideal_side);
    let budget = gap::numerator(a, b, packet,
        side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, real_side, true),
        side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, ideal_side, false));
    &&& fixed_tape(real_side, roster, row.tape) && fixed_tape(ideal_side, roster, row.tape)
    &&& app::qualifies::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, real_side.arm, real_side.cuts, true)
    &&& app::qualifies::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, ideal_side.arm, ideal_side.cuts, false)
    &&& recorded(row.real, a) && recorded(row.ideal, b)
    &&& row.real_scale * row.real.total == real_denominator && row.ideal_scale * row.ideal.total == ideal_denominator
    &&& price.precision > 0
    &&& hybrid::sensitive::qualified::<N, _>(roster, seq![], game.driver, game.initial, fuel, price.precision, price.caps)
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
    real_side: Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: Side<R, Y, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    price: Price, real_denominator: nat, ideal_denominator: nat, precision: nat,
)
    requires support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(
            p, enrollment, roster, body, fuel, row, real_side, ideal_side, price, real_denominator, ideal_denominator, precision),
    ensures mix::qualified(row, real_denominator, ideal_denominator, precision),
{
    hide(app::terminal_covered);
    hide(arm::counts);
    let fixed = on_tape(p, row.tape);
    let game = game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row.tape);
    preserves_tape(p, row.tape);
    app::application::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.boundary, enrollment.returned,
        enrollment.terminal, roster, body, enrollment.epoch, enrollment.address, fuel,
        real_side.arm, ideal_side.arm, real_side.cuts, ideal_side.cuts, price.precision, price.caps);
    let packet = rate::packet::<N, _>(roster, game.driver, game.initial, fuel, price.precision, price.caps);
    let a = counts(p, roster, real_side);
    let b = counts(p, roster, ideal_side);
    let k = packet.precision * packet.roster;
    let budget = gap::numerator(a, b, packet,
        side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, real_side, true),
        side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, ideal_side, false));
    let fee = row.allowance * a.total * b.total;
    assert(recorded(row.real, a) && recorded(row.ideal, b));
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
    real_side: spec_fn(Z) -> Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: spec_fn(Z) -> Side<R, Y, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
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

} // verus!
