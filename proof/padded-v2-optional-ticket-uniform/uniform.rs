//! Use prequalified optional-ticket tapes with any original weights on their support.
use crate::{adaptive_law as law, envelope as host, gap, host_composition as combined, hybrid, mixture as mix,
    native_scored as native, optional_application as app, optional_arm as arm, optional_host_mixture as opt,
    pair_credit as credit, paired_law as paired, serial_timing as serial, silent_stop as silent, timing_session as timed};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, finite_oracle as f, noise_nk::Primitives};
use roster::{noise, support, two};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_is_commutative};
use vstd::prelude::*;

verus! {

pub open spec fn reweight<Z>(tapes: f::Law<Z>, conditional: spec_fn(Z) -> mix::Row<Z>) -> Seq<mix::Row<Z>> {
    tapes.map_values(|original: (Z, nat)| mix::Row {
        tape: original.0, weight: original.1, ..conditional(original.0)
    })
}

pub proof fn keeps_original_weights<Z>(tapes: f::Law<Z>, conditional: spec_fn(Z) -> mix::Row<Z>)
    ensures mix::tape_law(reweight(tapes, conditional)) == tapes,
        mix::weight(reweight(tapes, conditional)) == f::weight(tapes),
    decreases tapes.len(),
{
    let rows = reweight(tapes, conditional);
    assert(mix::tape_law(rows) =~= tapes);
    if tapes.len() > 0 {
        let prefix = tapes.drop_last();
        keeps_original_weights(prefix, conditional);
        assert(rows.drop_last() =~= reweight(prefix, conditional));
        assert(rows.last().weight == tapes.last().1);
    }
}

proof fn allowance_cap<Z>(rows: Seq<mix::Row<Z>>, limit: nat)
    requires forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0
        ==> rows[i].allowance <= limit,
    ensures mix::allowances(rows) <= mix::weight(rows) * limit,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        let row = rows.last();
        assert forall|i: int| 0 <= i < prefix.len() && (#[trigger] prefix[i]).weight > 0
            implies prefix[i].allowance <= limit by { assert(prefix[i] == rows[i]); }
        allowance_cap(prefix, limit);
        assert(row == rows[rows.len() - 1]);
        assert(row.weight * row.allowance <= row.weight * limit) by(nonlinear_arith)
            requires row.weight == 0 || row.allowance <= limit;
        assert(mix::weight(rows) * limit == mix::weight(prefix) * limit + row.weight * limit)
            by(nonlinear_arith) requires mix::weight(rows) == mix::weight(prefix) + row.weight;
    } else {
        assert(mix::weight(rows) * limit == 0) by(nonlinear_arith) requires mix::weight(rows) == 0;
    }
}

pub type Claims<X, L, M, A, H, E> = spec_fn(X) -> Seq<credit::Claim<L, M, host::Round<A, H, E>>>;

pub open spec fn compact_root<X, L, M, C, A, H, E>(a: arm::Arm<L, M, A, H, E>,
    x: X, map: rate::MapStart<X, L, M, C>, policy: host::Policy<C, A, H>, claims: Claims<X, L, M, A, H, E>,
) -> nat {
    if a.depth == 0 || host::stop(policy, map(x).2)(a.history) { law::volume(a.width, a.depth) }
    else { law::sum(claims(x), |c: credit::Claim<L, M, host::Round<A, H, E>>| c.submitted) }
}

pub open spec fn qualified_credit<X, L, M, C, A, H, E>(a: arm::Arm<L, M, A, H, E>,
    x: X, map: rate::MapStart<X, L, M, C>, policy: host::Policy<C, A, H>, claims: Claims<X, L, M, A, H, E>,
) -> bool {
    let (left, right, tape) = map(x);
    let l = silent::world(a.left, policy, tape);
    let r = silent::world(a.right, policy, tape);
    let done = host::stop(policy, tape);
    a.depth > 0 && !done(a.history) ==> {
        &&& credit::unique(claims(x))
        &&& forall|j: int| 0 <= j < claims(x).len() ==> credit::sound(l(left, a.history), r(right, a.history),
            paired::couple(l, r), done, a.history, a.width, (a.depth - 1) as nat, #[trigger] claims(x)[j])
    }
}

proof fn expectation_le<X>(rows: f::Law<X>, a: spec_fn(X) -> nat, b: spec_fn(X) -> nat)
    requires forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> a(rows[i].0) <= b(rows[i].0),
    ensures f::expectation(rows, a) <= f::expectation(rows, b),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        let last = rows.last();
        assert forall|i: int| 0 <= i < prior.len() && (#[trigger] prior[i]).1 > 0 implies
            a(prior[i].0) <= b(prior[i].0) by { assert(prior[i] == rows[i]); }
        expectation_le(prior, a, b);
        assert(last == rows[rows.len() - 1]);
        assert(last.1 * a(last.0) <= last.1 * b(last.0)) by(nonlinear_arith)
            requires last.1 == 0 || a(last.0) <= b(last.0);
    }
}

pub proof fn weighted_compact_retained<X, L, M, C, A, H, E>(a: arm::Arm<L, M, A, H, E>,
    rows: f::Law<X>, map: rate::MapStart<X, L, M, C>, policy: host::Policy<C, A, H>,
    test: host::Test<C, A, H, E>, claims: Claims<X, L, M, A, H, E>,
)
    requires a.width > 0, arm::normalized(a.left, a.width), arm::normalized(a.right, a.width),
        forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==>
            qualified_credit(a, rows[i].0, map, policy, claims),
    ensures f::expectation(rows, |x: X| compact_root(a, x, map, policy, claims))
        <= arm::counts(a, rows, map, policy, test).retained,
{
    let keep = |x: X| compact_root(a, x, map, policy, claims);
    let get = |x: X| arm::row_for(a, x, map, policy, test);
    let actual = |x: X| get(x).retained;
    assert(arm::counts(a, rows, map, policy, test).retained == f::expectation(rows, actual));
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies
        keep(rows[i].0) <= actual(rows[i].0) by {
        let x = rows[i].0;
        let (left, right, tape) = map(x);
        let done = host::stop(policy, tape);
        if a.depth > 0 && !done(a.history) {
            let l = silent::world(a.left, policy, tape);
            let r = silent::world(a.right, policy, tape);
            assert forall|state: L, h: host::History<A, H, E>| #[trigger] l(state, h).len() == a.width by {
                let action = host::host_action(policy, tape, h).unwrap_or(arbitrary::<A>());
                assert((a.left)(state, h, action).len() == a.width);
            }
            assert forall|state: M, h: host::History<A, H, E>| #[trigger] r(state, h).len() == a.width by {
                let action = host::host_action(policy, tape, h).unwrap_or(arbitrary::<A>());
                assert((a.right)(state, h, action).len() == a.width);
            }
            credit::original_action_credit(l, r, left, right, claims(x), done, a.history, a.width, (a.depth - 1) as nat);
        }
    }
    expectation_le(rows, keep, actual);
}

pub struct Audit {
    pub retained_real: nat,
    pub retained_ideal: nat,
    pub uncovered_real: nat,
    pub uncovered_ideal: nat,
}

pub open spec fn compact_budget(a: combined::Counts, b: combined::Counts, packet: combined::Packet, audit: Audit) -> nat {
    gap::numerator(combined::Counts { retained: audit.retained_real, ..a },
        combined::Counts { retained: audit.retained_ideal, ..b }, packet, audit.uncovered_real, audit.uncovered_ideal)
}

pub proof fn compact_budget_is_conservative(a: combined::Counts, b: combined::Counts, packet: combined::Packet,
    exact_real: nat, exact_ideal: nat, audit: Audit,
)
    requires a.retained <= a.total, b.retained <= b.total,
        audit.retained_real <= a.retained, audit.retained_ideal <= b.retained,
        exact_real <= audit.uncovered_real, exact_ideal <= audit.uncovered_ideal,
    ensures gap::numerator(a, b, packet, exact_real, exact_ideal) <= compact_budget(a, b, packet, audit),
{
    let ra = combined::Counts { retained: audit.retained_real, ..a };
    let rb = combined::Counts { retained: audit.retained_ideal, ..b };
    let outer = combined::charge(a) * b.total + combined::charge(b) * a.total;
    let conservative_outer = combined::charge(ra) * b.total + combined::charge(rb) * a.total;
    let partial = exact_real * b.total + exact_ideal * a.total;
    let conservative_partial = audit.uncovered_real * b.total + audit.uncovered_ideal * a.total;
    assert(combined::charge(a) <= combined::charge(ra) && combined::charge(b) <= combined::charge(rb));
    lemma_mul_inequality(combined::charge(a) as int, combined::charge(ra) as int, b.total as int);
    lemma_mul_inequality(combined::charge(b) as int, combined::charge(rb) as int, a.total as int);
    lemma_mul_inequality(outer as int, conservative_outer as int, (packet.precision * packet.roster) as int);
    lemma_mul_inequality(exact_real as int, audit.uncovered_real as int, b.total as int);
    lemma_mul_inequality(exact_ideal as int, audit.uncovered_ideal as int, a.total as int);
    lemma_mul_inequality(partial as int, conservative_partial as int, packet.precision as int);
    lemma_mul_is_commutative((packet.precision * packet.roster) as int, outer as int);
    lemma_mul_is_commutative((packet.precision * packet.roster) as int, conservative_outer as int);
    lemma_mul_is_commutative(packet.precision as int, partial as int);
    lemma_mul_is_commutative(packet.precision as int, conservative_partial as int);
}

pub proof fn compact_fits_trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, row: mix::Row<Z>,
    real_side: opt::Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: opt::Side<R, Y, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    price: opt::Price, a_den: nat, b_den: nat, precision: nat, audit: Audit,
)
    requires ({
        let fixed = opt::on_tape(p, row.tape);
        let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row.tape);
        let packet = rate::packet::<N, _>(roster, game.driver, game.initial, fuel, price.precision, price.caps);
        let a = opt::counts(p, roster, real_side);
        let b = opt::counts(p, roster, ideal_side);
        &&& opt::fixed_tape(real_side, roster, row.tape) && opt::fixed_tape(ideal_side, roster, row.tape)
        &&& app::qualifies::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game,
            real_side.arm, real_side.cuts, true)
        &&& app::qualifies::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game,
            ideal_side.arm, ideal_side.cuts, false)
        &&& opt::recorded(row.real, a) && opt::recorded(row.ideal, b)
        &&& row.real_scale * row.real.total == a_den && row.ideal_scale * row.ideal.total == b_den
        &&& price.precision > 0
        &&& hybrid::sensitive::qualified::<N, _>(roster, seq![], game.driver, game.initial, fuel, price.precision, price.caps)
        &&& a.retained <= a.total && b.retained <= b.total
        &&& audit.retained_real <= a.retained && audit.retained_ideal <= b.retained
        &&& opt::side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, real_side, true)
            <= audit.uncovered_real
        &&& opt::side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, ideal_side, false)
            <= audit.uncovered_ideal
        &&& precision * compact_budget(a, b, packet, audit)
            <= (packet.precision * packet.roster) * (row.allowance * a.total * b.total)
    }),
    ensures opt::trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
        row, real_side, ideal_side, price, a_den, b_den, precision),
{
    let fixed = opt::on_tape(p, row.tape);
    let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row.tape);
    let packet = rate::packet::<N, _>(roster, game.driver, game.initial, fuel, price.precision, price.caps);
    let a = opt::counts(p, roster, real_side);
    let b = opt::counts(p, roster, ideal_side);
    let exact_real = opt::side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, real_side, true);
    let exact_ideal = opt::side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, ideal_side, false);
    compact_budget_is_conservative(a, b, packet, exact_real, exact_ideal, audit);
    let target = compact_budget(a, b, packet, audit);
    let budget = gap::numerator(a, b, packet, exact_real, exact_ideal);
    lemma_mul_inequality(budget as int, target as int, precision as int);
    lemma_mul_is_commutative(budget as int, precision as int);
    lemma_mul_is_commutative(target as int, precision as int);
}

pub proof fn uniform_application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tapes: f::Law<Z>, qualified_support: Set<Z>,
    conditional: spec_fn(Z) -> mix::Row<Z>,
    real_side: spec_fn(Z) -> opt::Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: spec_fn(Z) -> opt::Side<R, Y, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    prices: spec_fn(Z) -> opt::Price, a_den: nat, b_den: nat, precision: nat, limit: nat,
)
    requires support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        a_den > 0, b_den > 0, precision > 0, f::weight(tapes) > 0,
        forall|i: int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> qualified_support.contains(tapes[i].0),
        forall|z: Z| #[trigger] qualified_support.contains(z) ==> ({
            let row = conditional(z);
            &&& row.tape == z && row.allowance <= limit
            &&& opt::trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
                row, real_side(z), ideal_side(z), prices(z), a_den, b_den, precision)
        }),
    ensures ({
        let rows = reweight(tapes, conditional);
        let mass = f::weight(tapes);
        let a = a_den * mass;
        let b = b_den * mass;
        let diff = mix::signed(mix::real(rows), a, mix::ideal(rows), b);
        &&& mix::tape_law(rows) == tapes
        &&& (precision as int) * diff <= (a * b) * limit
        &&& -(precision as int) * diff <= (a * b) * limit
    }),
{
    let rows = reweight(tapes, conditional);
    keeps_original_weights(tapes, conditional);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0 implies ({
        let row = rows[i];
        &&& row.allowance <= limit
        &&& opt::trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
            row, real_side(row.tape), ideal_side(row.tape), prices(row.tape), a_den, b_den, precision)
    }) by {
        let original = tapes[i];
        let z = original.0;
        assert(qualified_support.contains(z));
        let certified = conditional(z);
        assert(rows[i] == (mix::Row { weight: original.1, ..certified }));
    }
    opt::randomized::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, tapes, rows,
        real_side, ideal_side, prices, a_den, b_den, precision);
    allowance_cap(rows, limit);
    let mass = f::weight(tapes);
    let pre = a_den * b_den * mass;
    lemma_mul_inequality(mix::allowances(rows) as int, (mass * limit) as int, pre as int);
    lemma_mul_is_commutative(mix::allowances(rows) as int, pre as int);
    lemma_mul_is_commutative((mass * limit) as int, pre as int);
    assert(pre * (mass * limit) == ((a_den * mass) * (b_den * mass)) * limit) by(nonlinear_arith)
        requires pre == a_den * b_den * mass;
}

} // verus!
