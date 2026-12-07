//! Use policy-independent optional graphs in the original normalized serial application.
use crate::{all_policy, auxiliary as aux, envelope as host, hybrid, mixture as mix, native_scored as native,
    optional_application as app, optional_arm as arm, optional_host_mixture as opt, raw_application as raw,
    serial_timing as serial, soundness, timing_session as timed, uniform};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, finite_oracle as f, noise_nk::Primitives};
use roster::{noise, support, two, workers as w};
use vstd::prelude::*;

verus! {

pub type Policy<Z, Q, V> = host::Policy<Z, timed::Action<Q>, timed::Public<V>>;
pub type Registry<Q, V> = all_policy::Registry<timed::Action<Q>, timed::Public<V>>;
pub type Side<L, X, M, B, C, G, K, Q, V, Z> = opt::Side<L, X, M, serial::Session<B, C, G, K, Q, V>, Z, Q, V>;

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Original<L, X, M, Z, Q, V> {
    pub arm: app::Arm<L, M, Q, V>,
    pub kernel: raw::Kernel<X>,
    pub map: rate::MapStart<(w::Rows, X), L, M, Z>,
    pub copies: nat,
    pub source: soundness::SerialSource<X, L, M, Q, V>,
}

#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct PacketCuts<X, S, M, Q, V> {
    pub guides: arm::Guides<(w::Rows, X), S, M, timed::Action<Q>, timed::Public<V>, aux::Private>,
    pub claimed: spec_fn((w::Rows, X)) -> bool,
}

#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(Y)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Trial<X, Y, S, M, I, Z, Q, V> {
    pub real_cuts: PacketCuts<X, S, M, Q, V>,
    pub ideal_cuts: PacketCuts<Y, S, I, Q, V>,
    pub row: mix::Row<Z>,
    pub price: opt::Price,
}

pub struct Limit {
    pub real_denominator: nat,
    pub ideal_denominator: nat,
    pub precision: nat,
    pub allowance: nat,
}

pub open spec fn on_policy<P: Primitives, B, C, G, K, Q, V, Z>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, policy: Policy<Z, Q, V>,
) -> timed::Setup<P, B, C, G, K, Q, V, Z> {
    timed::Setup { policy, ..base }
}

pub proof fn original_policy_and_test<P: Primitives, B, C, G, K, Q, V, Z>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, policy: Policy<Z, Q, V>,
)
    ensures on_policy(base, policy).policy == policy,
        on_policy(base, policy).test == base.test, on_policy(base, policy).native == base.native,
{}

pub open spec fn side<L, X, M, B, C, G, K, Q, V, Z>(original: Original<L, X, M, Z, Q, V>,
    cuts: PacketCuts<X, serial::Session<B, C, G, K, Q, V>, M, Q, V>,
) -> Side<L, X, M, B, C, G, K, Q, V, Z> {
    opt::Side { arm: original.arm, cuts: app::Attachment {
        kernel: original.kernel, map: original.map, copies: original.copies,
        guides: cuts.guides, claimed: cuts.claimed,
    } }
}

pub open spec fn rooted<L, X, M, Z, Q, V>(original: Original<L, X, M, Z, Q, V>,
    roster: hybrid::Roster, tape: Z, allowed: soundness::SerialAuthority<Q, V>, registry: Registry<Q, V>,
) -> bool {
    let rows = soundness::attached_rows(roster, original.kernel);
    &&& all_policy::original_roots(original.arm, rows, original.map, allowed, registry, original.source)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> (original.map)(rows[i].0).2 == tape
}

pub open spec fn packet_qualified<N: noise::Primitives, D: Hash, P: Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    fixed: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, game: app::Game<B, C, G, K, Q, V, Z>,
    original: Original<L, X, M, Z, Q, V>, cuts: PacketCuts<X, serial::Session<B, C, G, K, Q, V>, M, Q, V>, bit: bool,
) -> bool {
    let model = side(original, cuts);
    let rows = soundness::attached_rows(game.roster, original.kernel);
    let legal = app::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(
        fixed, enrollment.terminal, game, cuts.claimed, bit);
    &&& app::qualifies::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment.terminal, game, model.arm, model.cuts, bit)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && (original.source.packet_covered)(rows[i].0)
        ==> legal(rows[i].0)
}

proof fn qualify_side<N: noise::Primitives, D: Hash, P: Primitives, L, X, M, B, C, G, K, Q, V, Z>(
    fixed: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, game: app::Game<B, C, G, K, Q, V, Z>,
    original: Original<L, X, M, Z, Q, V>, cuts: PacketCuts<X, serial::Session<B, C, G, K, Q, V>, M, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: Registry<Q, V>, tape: Z, bit: bool,
)
    requires rooted(original, game.roster, tape, allowed, registry),
        host::lawful(game.policy, tape, allowed),
        packet_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game, original, cuts, bit),
    ensures soundness::side_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(
        fixed, enrollment, game, side(original, cuts), original.source, allowed, tape, bit),
{
    hide(app::terminal_covered);
    let rows = soundness::attached_rows(game.roster, original.kernel);
    let legal = app::terminal_covered::<N, D, _, _, _, _, _, _, _, _, _>(
        fixed, enrollment.terminal, game, cuts.claimed, bit);
    all_policy::original_release_qualification(original.arm, rows, original.map, allowed,
        registry, original.source, game.policy, legal);
}

pub open spec fn native_trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tape: Z,
    real_side: Original<L, X, M, Z, Q, V>, ideal_side: Original<R, Y, I, Z, Q, V>,
    witness: Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>, bound: Limit,
) -> bool {
    let fixed = opt::on_tape(p, tape);
    let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, tape);
    let l = side(real_side, witness.real_cuts);
    let r = side(ideal_side, witness.ideal_cuts);
    let row = witness.row;
    let price = witness.price;
    let packet = rate::packet::<N, _>(roster, game.driver, game.initial, fuel, price.precision, price.caps);
    let a = opt::counts(p, roster, l);
    let b = opt::counts(p, roster, r);
    let audit = soundness::measured(roster, l, r, real_side.source, ideal_side.source);
    &&& packet_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game,
        real_side, witness.real_cuts, true)
    &&& packet_qualified::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game,
        ideal_side, witness.ideal_cuts, false)
    &&& row.tape == tape && row.allowance <= bound.allowance
    &&& opt::recorded(row.real, a) && opt::recorded(row.ideal, b)
    &&& row.real_scale * row.real.total == bound.real_denominator
    &&& row.ideal_scale * row.ideal.total == bound.ideal_denominator
    &&& price.precision > 0
    &&& hybrid::sensitive::qualified::<N, _>(roster, seq![], game.driver, game.initial, fuel, price.precision, price.caps)
    &&& bound.precision * uniform::compact_budget(a, b, packet, audit)
        <= (packet.precision * packet.roster) * (row.allowance * a.total * b.total)
}

proof fn original_trial<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat, tape: Z,
    real_side: Original<L, X, M, Z, Q, V>, ideal_side: Original<R, Y, I, Z, Q, V>,
    witness: Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: Registry<Q, V>, bound: Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        rooted(real_side, roster, tape, allowed, registry), rooted(ideal_side, roster, tape, allowed, registry),
        host::lawful(p.policy, tape, allowed),
        native_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
            tape, real_side, ideal_side, witness, bound),
    ensures opt::trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
        witness.row, side(real_side, witness.real_cuts), side(ideal_side, witness.ideal_cuts), witness.price,
        bound.real_denominator, bound.ideal_denominator, bound.precision),
{
    hide(app::terminal_covered);
    let fixed = opt::on_tape(p, tape);
    let game = opt::game_on_tape::<D, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel, tape);
    qualify_side::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game,
        real_side, witness.real_cuts, allowed, registry, tape, true);
    qualify_side::<N, D, _, _, _, _, _, _, _, _, _, _, _>(fixed, enrollment, game,
        ideal_side, witness.ideal_cuts, allowed, registry, tape, false);
    soundness::selected_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
        witness.row, side(real_side, witness.real_cuts), side(ideal_side, witness.ideal_cuts), real_side.source,
        ideal_side.source, allowed, witness.price, bound.real_denominator, bound.ideal_denominator, bound.precision);
}

pub open spec fn bounds<Z>(tapes: f::Law<Z>, conditional: spec_fn(Z) -> mix::Row<Z>, bound: Limit) -> bool {
    let rows = uniform::reweight(tapes, conditional);
    let mass = f::weight(tapes);
    let a = bound.real_denominator * mass;
    let b = bound.ideal_denominator * mass;
    let diff = mix::signed(mix::real(rows), a, mix::ideal(rows), b);
    &&& mix::tape_law(rows) == tapes
    &&& (bound.precision as int) * diff <= (a * b) * bound.allowance
    &&& -(bound.precision as int) * diff <= (a * b) * bound.allowance
}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, policy: Policy<Z, Q, V>,
    enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>,
    fuel: nat, tapes: f::Law<Z>, qualified_support: Set<Z>,
    real_side: spec_fn(Z) -> Original<L, X, M, Z, Q, V>, ideal_side: spec_fn(Z) -> Original<R, Y, I, Z, Q, V>,
    witness: spec_fn(Z) -> Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: Registry<Q, V>, bound: Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, two::scale() > 0, f::weight(tapes) > 0,
        bound.real_denominator > 0, bound.ideal_denominator > 0, bound.precision > 0,
        forall|i: int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> qualified_support.contains(tapes[i].0),
        forall|z: Z| #[trigger] qualified_support.contains(z) ==> ({
            &&& rooted(real_side(z), roster, z, allowed, registry)
            &&& rooted(ideal_side(z), roster, z, allowed, registry)
            &&& host::lawful(policy, z, allowed)
            &&& native_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(on_policy(base, policy),
                enrollment, roster, body, fuel, z, real_side(z), ideal_side(z), witness(z), bound)
        }),
    ensures bounds(tapes, |z: Z| witness(z).row, bound),
{
    let p = on_policy(base, policy);
    original_policy_and_test(base, policy);
    let conditional = |z: Z| witness(z).row;
    let real_typed = |z: Z| side(real_side(z), witness(z).real_cuts);
    let ideal_typed = |z: Z| side(ideal_side(z), witness(z).ideal_cuts);
    let prices = |z: Z| witness(z).price;
    assert forall|z: Z| #[trigger] qualified_support.contains(z) implies ({
        let row = conditional(z);
        &&& row.tape == z && row.allowance <= bound.allowance
        &&& opt::trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
            row, real_typed(z), ideal_typed(z), prices(z), bound.real_denominator, bound.ideal_denominator, bound.precision)
    }) by {
        original_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body, fuel,
            z, real_side(z), ideal_side(z), witness(z), allowed, registry, bound);
    }
    uniform::uniform_application::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(p, enrollment, roster, body,
        fuel, tapes, qualified_support, conditional, real_typed, ideal_typed, prices,
        bound.real_denominator, bound.ideal_denominator, bound.precision, bound.allowance);
}


pub open spec fn lawful_on_support<Z, Q, V>(policy: Policy<Z, Q, V>, qualified_support: Set<Z>,
    allowed: soundness::SerialAuthority<Q, V>,
) -> bool {
    forall|z: Z| #[trigger] qualified_support.contains(z) ==> host::lawful(policy, z, allowed)
}

pub open spec fn class_bound<X, Y, S, M, I, Z, Q, V>(tapes: f::Law<Z>,
    witness: spec_fn(Policy<Z, Q, V>, Z) -> Trial<X, Y, S, M, I, Z, Q, V>,
    policy: Policy<Z, Q, V>, bound: Limit,
) -> bool {
    bounds(tapes, |z: Z| witness(policy, z).row, bound)
}

pub proof fn across_class<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    base: timed::Setup<P, B, C, G, K, Q, V, Z>, admitted: spec_fn(Policy<Z, Q, V>) -> bool,
    enrollment: opt::Enrollment<Q, V>, roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>,
    fuel: nat, tapes: f::Law<Z>, qualified_support: Set<Z>,
    real_side: spec_fn(Z) -> Original<L, X, M, Z, Q, V>, ideal_side: spec_fn(Z) -> Original<R, Y, I, Z, Q, V>,
    witness: spec_fn(Policy<Z, Q, V>, Z) -> Trial<X, Y, serial::Session<B, C, G, K, Q, V>, M, I, Z, Q, V>,
    allowed: soundness::SerialAuthority<Q, V>, registry: Registry<Q, V>, bound: Limit,
)
    requires support::mass(hybrid::laws(roster)) > 0, two::scale() > 0, f::weight(tapes) > 0,
        bound.real_denominator > 0, bound.ideal_denominator > 0, bound.precision > 0,
        forall|i: int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> qualified_support.contains(tapes[i].0),
        forall|z: Z| #[trigger] qualified_support.contains(z) ==>
            rooted(real_side(z), roster, z, allowed, registry) && rooted(ideal_side(z), roster, z, allowed, registry),
        forall|policy: Policy<Z, Q, V>, z: Z| admitted(policy) && host::lawful(policy, z, allowed)
            && qualified_support.contains(z) ==>
            native_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(on_policy(base, policy),
                enrollment, roster, body, fuel, z, real_side(z), ideal_side(z), #[trigger] witness(policy, z), bound),
    ensures forall|policy: Policy<Z, Q, V>| admitted(policy) && lawful_on_support(policy, qualified_support, allowed)
        ==> #[trigger] class_bound(tapes, witness, policy, bound),
{
    assert forall|policy: Policy<Z, Q, V>| admitted(policy) && lawful_on_support(policy, qualified_support, allowed)
        implies #[trigger] class_bound(tapes, witness, policy, bound) by {
        let certified = |z: Z| witness(policy, z);
        assert forall|z: Z| #[trigger] qualified_support.contains(z) implies ({
            &&& rooted(real_side(z), roster, z, allowed, registry)
            &&& rooted(ideal_side(z), roster, z, allowed, registry)
            &&& host::lawful(policy, z, allowed)
            &&& native_trial::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(on_policy(base, policy),
                enrollment, roster, body, fuel, z, real_side(z), ideal_side(z), certified(z), bound)
        }) by {
            assert(host::lawful(policy, z, allowed));
            assert(certified(z) == witness(policy, z));
        }
        application::<N, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _>(base, policy, enrollment, roster, body,
            fuel, tapes, qualified_support, real_side, ideal_side, certified, allowed, registry, bound);
        let calculated = |z: Z| certified(z).row;
        let original = |z: Z| witness(policy, z).row;
        assert(calculated =~= original);
        assert(bounds(tapes, original, bound));
    }
}

} // verus!
