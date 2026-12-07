//! Derive the compact release charge from exact original attachment weights.
use crate::{action_minimum as actions, adaptive_law as law, envelope as host,
    hybrid, mixture as mix, native_scored as native, optional_application as app, optional_arm as arm,
    optional_host_mixture as opt, population as pop, raw_application as raw, serial_timing as serial,
    timing_session as timed, uniform};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, finite_oracle as f, noise_nk::Primitives};
use roster::{noise, support, two, workers as w};
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Source<X, L, R, A, H, E> {
    pub root_authorized: spec_fn(X) -> bool,
    pub packet_covered: spec_fn(X) -> bool,
    pub graph: spec_fn(X) -> actions::Graph<L, R, A, H, E>,
    pub priced_reserve: spec_fn(X) -> nat,
}

pub open spec fn qualified<X, L, M, Z, A, H, E>(a: arm::Arm<L, M, A, H, E>, rows: f::Law<X>,
    map: rate::MapStart<X, L, M, Z>, policy: host::Policy<Z, A, H>, allowed: actions::Authority<A, H>,
    legal: spec_fn(X) -> bool, source: Source<X, L, M, A, H, E>,
) -> bool {
    forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> ({
        let x = rows[i].0;
        let (left, right, tape) = map(x);
        let graph = (source.graph)(x);
        &&& ((source.packet_covered)(x) ==> legal(x))
        &&& if (source.root_authorized)(x) {
            &&& actions::certified(graph, a.left, a.right, allowed, policy, tape, a.width)
            &&& (source.priced_reserve)(x) <= actions::reserve(graph, left, right, a.history, a.width, a.depth)
        } else {
            (source.priced_reserve)(x) == 0
        }
    })
}

pub open spec fn uncovered_weight<X, L, M, A, H, E>(rows: f::Law<X>, source: Source<X, L, M, A, H, E>) -> nat {
    f::expectation(rows, |x: X| if (source.packet_covered)(x) { 0nat } else { 1nat })
}

pub open spec fn audited_slack<X, L, M, A, H, E>(rows: f::Law<X>, source: Source<X, L, M, A, H, E>,
    width: nat, depth: nat, roster_mass: nat,
) -> nat {
    (law::volume(width, depth) * uncovered_weight(rows, source)) * roster_mass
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

pub proof fn audited_arm<X, L, M, Z, A, H, E>(a: arm::Arm<L, M, A, H, E>, rows: f::Law<X>,
    map: rate::MapStart<X, L, M, Z>, policy: host::Policy<Z, A, H>, test: host::Test<Z, A, H, E>,
    allowed: actions::Authority<A, H>, legal: spec_fn(X) -> bool, source: Source<X, L, M, A, H, E>, roster_mass: nat,
)
    requires a.width > 0, arm::normalized(a.left, a.width), arm::normalized(a.right, a.width),
        forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> host::lawful(policy, map(rows[i].0).2, allowed),
        qualified(a, rows, map, policy, allowed, legal, source),
    ensures f::expectation(rows, source.priced_reserve) <= arm::counts(a, rows, map, policy, test).retained,
        arm::allowance(rows, legal, a.width, a.depth, roster_mass) <= audited_slack(rows, source, a.width, a.depth, roster_mass),
{
    let count = |x: X| arm::row_for(a, x, map, policy, test);
    let retained = |x: X| count(x).retained;
    let priced = source.priced_reserve;
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies
        priced(rows[i].0) <= retained(rows[i].0) by {
        let x = rows[i].0;
        let graph = (source.graph)(x);
        let (left, right, tape) = map(x);
        if (source.root_authorized)(x) {
            actions::selected_survival(graph, a.left, a.right, allowed, policy, tape,
                left, right, a.history, a.width, a.depth);
        }
    }
    expectation_le(rows, priced, retained);
    let uncovered_original = |x: X| if legal(x) { 0nat } else { 1nat };
    let uncovered_audit = |x: X| if (source.packet_covered)(x) { 0nat } else { 1nat };
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies
        uncovered_original(rows[i].0) <= uncovered_audit(rows[i].0) by {
        if (source.packet_covered)(rows[i].0) { assert(legal(rows[i].0)); }
    }
    expectation_le(rows, uncovered_original, uncovered_audit);
    let d = law::volume(a.width, a.depth);
    let o = f::expectation(rows, uncovered_original);
    let s = f::expectation(rows, uncovered_audit);
    assert(d * o <= d * s) by(nonlinear_arith) requires o <= s;
    lemma_mul_inequality((d * o) as int, (d * s) as int, roster_mass as int);
}

pub type SerialSource<X, L, M, Q, V> =
    Source<(w::Rows, X), L, M, timed::Action<Q>, timed::Public<V>, crate::auxiliary::Private>;

pub open spec fn attached_rows<X>(roster: hybrid::Roster, kernel: raw::Kernel<X>) -> f::Law<(w::Rows, X)> {
    raw::paired(pop::rows(hybrid::laws(roster)), kernel)
}

pub open spec fn measured<L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    roster: hybrid::Roster,
    real_side: opt::Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: opt::Side<R, Y, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    real_evidence: SerialSource<X, L, M, Q, V>, ideal_evidence: SerialSource<Y, R, I, Q, V>,
) -> uniform::Audit {
    let l = attached_rows(roster, real_side.cuts.kernel);
    let r = attached_rows(roster, ideal_side.cuts.kernel);
    let mass = support::mass(hybrid::laws(roster));
    uniform::Audit {
        retained_real: f::expectation(l, real_evidence.priced_reserve),
        retained_ideal: f::expectation(r, ideal_evidence.priced_reserve),
        uncovered_real: audited_slack(l, real_evidence, real_side.arm.width, real_side.arm.depth, mass),
        uncovered_ideal: audited_slack(r, ideal_evidence, ideal_side.arm.width, ideal_side.arm.depth, mass),
    }
}


pub type SerialAuthority<Q, V> = actions::Authority<timed::Action<Q>, timed::Public<V>>;

pub open spec fn side_qualified<N: noise::Primitives, D: Hash, P: Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    fixed: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, game: app::Game<B, C, G, K, Q, V, Z>,
    side: opt::Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    source: SerialSource<X, L, M, Q, V>, allowed: SerialAuthority<Q, V>, tape: Z, bit: bool,
) -> bool {
    let rows = attached_rows(game.roster, side.cuts.kernel);
    let legal = app::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, side.cuts.claimed, bit);
    &&& opt::fixed_tape(side, game.roster, tape)
    &&& host::lawful(game.policy, tape, allowed)
    &&& app::qualifies::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, side.arm, side.cuts, bit)
    &&& qualified(side.arm, rows, side.cuts.map, game.policy, allowed, legal, source)
}

pub proof fn checked_side<N: noise::Primitives, D: Hash, P: Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    fixed: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, game: app::Game<B, C, G, K, Q, V, Z>,
    side: opt::Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    source: SerialSource<X, L, M, Q, V>, allowed: SerialAuthority<Q, V>, tape: Z, bit: bool,
)
    requires side_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game, side, source, allowed, tape, bit),
        fixed.policy == game.policy, fixed.test == game.test,
    ensures ({
        let rows = attached_rows(game.roster, side.cuts.kernel);
        let count = opt::counts(fixed, game.roster, side);
        let mass = support::mass(hybrid::laws(game.roster));
        &&& count.retained <= count.total
        &&& f::expectation(rows, source.priced_reserve) <= count.retained
        &&& opt::side_allowance::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, side, bit)
            <= audited_slack(rows, source, side.arm.width, side.arm.depth, mass)
    }),
{
    hide(app::terminal_covered);
    let legal = app::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, side.cuts.claimed, bit);
    let rows = attached_rows(game.roster, side.cuts.kernel);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies
        host::lawful(game.policy, (side.cuts.map)(rows[i].0).2, allowed) by {
        opt::keeps_original_attachment_tape(side, game.roster, tape, i);
    }
    audited_arm(side.arm, rows, side.cuts.map, game.policy, game.test, allowed, legal, source,
        support::mass(hybrid::laws(game.roster)));
    arm::attached::<N, _, _, _, _, _, _, _, _>(side.arm, side.cuts.kernel, side.cuts.map, side.cuts.copies,
        side.cuts.guides, legal, game, game.roster, game.initial, game.fuel, bit);
}

pub proof fn selected_trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, row: mix::Row<Z>,
    real_side: opt::Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_side: opt::Side<R, Y, I, serial::Session<B, C, G, K, Q, V>, Z, Q, V>,
    real_evidence: SerialSource<X, L, M, Q, V>, ideal_evidence: SerialSource<Y, R, I, Q, V>,
    allowed: SerialAuthority<Q, V>, price: opt::Price, a_den: nat, b_den: nat, precision: nat,
)
    requires support::mass(hybrid::laws(roster)) > 0, two::scale() > 0, ({
        let fixed = opt::on_tape(p, row.tape);
        let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row.tape);
        let packet = rate::packet::<N, _>(roster, game.driver, game.initial, fuel, price.precision, price.caps);
        let a = opt::counts(p, roster, real_side);
        let b = opt::counts(p, roster, ideal_side);
        let audit = measured(roster, real_side, ideal_side, real_evidence, ideal_evidence);
        &&& side_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game, real_side, real_evidence, allowed, row.tape, true)
        &&& side_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game, ideal_side, ideal_evidence, allowed, row.tape, false)
        &&& opt::recorded(row.real, a) && opt::recorded(row.ideal, b)
        &&& row.real_scale * row.real.total == a_den && row.ideal_scale * row.ideal.total == b_den
        &&& price.precision > 0
        &&& hybrid::sensitive::qualified::<N, _>(roster, seq![], game.driver, game.initial, fuel, price.precision, price.caps)
        &&& precision * uniform::compact_budget(a, b, packet, audit)
            <= (packet.precision * packet.roster) * (row.allowance * a.total * b.total)
    }),
    ensures opt::trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
        row, real_side, ideal_side, price, a_den, b_den, precision),
        mix::qualified(row, a_den, b_den, precision),
{
    hide(app::terminal_covered);
    let fixed = opt::on_tape(p, row.tape);
    let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, row.tape);
    checked_side::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game, real_side, real_evidence, allowed, row.tape, true);
    checked_side::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game, ideal_side, ideal_evidence, allowed, row.tape, false);
    uniform::compact_fits_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
        row, real_side, ideal_side, price, a_den, b_den, precision, measured(roster, real_side, ideal_side, real_evidence, ideal_evidence));
    opt::fixed_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
        row, real_side, ideal_side, price, a_den, b_den, precision);
}

} // verus!
