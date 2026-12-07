//! The auxiliary presentation preserves the original roster's scored packet endpoint.
use crate::{
    adaptive_law as law, auxiliary as aux, branch, causal, causal_join, deterministic as det,
    envelope as host, host_composition as combined, hybrid, machine as m, ordinary,
    packet_chunks as chunks, population as pop, raw_application::{self as raw, packet_rate as rate},
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, traffic, two, workers as w};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Experiment<P: Primitives, B, C, G, K, Q, V> {
    pub runtime: ordinary::Setup<P, B, C, G>,
    pub authority: aux::Authority<K, Q, V>,
    pub roster: hybrid::Roster,
    pub initial: causal::Original<B, C, G>,
    pub fuel: nat,
}

#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(K)]
pub struct Population<X, L, Z, K> {
    pub kernel: raw::Kernel<X>,
    pub exterior: spec_fn((w::Rows, X)) -> (L, K, Z),
    pub copies: nat,
}

pub type Arm<L, Z, B, C, G, K, Q, V> =
    combined::Arm<L, aux::State<B, C, G, K>, Z, aux::Action<Q>, aux::Public<V>, aux::Private>;
pub type Reserve<L, B, C, G, K, Q, V> =
    branch::Reserve<L, aux::State<B, C, G, K>, aux::Round<Q, V>>;

pub open spec fn original_boundary<S>(driver: m::Driver<S>, cursor: chunks::Cursor<S>) -> bool {
    cursor.remaining == 0 || (driver.choose)(cursor.state.local).is_none()
}

// The consumed prefix can replace a segment of the original run. To keep the
// original score, its remainder must be genuinely exhausted or stopped.
pub proof fn full_endpoint<S>(channels: Seq<m::Channel>, driver: m::Driver<S>,
    start: chunks::Cursor<S>, consumed: nat, reached: chunks::Cursor<S>,
)
    requires reached == chunks::advance(channels, driver, start, consumed), original_boundary(driver, reached),
    ensures m::run(channels, driver, start.state, start.remaining) == reached.state.local,
{
    chunks::split(channels, driver, start, consumed);
}

proof fn an_unexecuted_packet_step_can_change_the_vote()
    ensures ({
        let driver = example_driver();
        let cursor = chunks::Cursor { state: m::initial(false, 0), remaining: 1 };
        &&& !original_boundary(driver, cursor)
        &&& !(driver.vote)(m::run(seq![], driver, cursor.state, 0))
        &&& (driver.vote)(m::run(seq![], driver, cursor.state, cursor.remaining))
    }),
{
    reveal_with_fuel(m::run, 2);
}

spec fn example_driver() -> m::Driver<bool> {
    m::Driver {
        choose: |ready: bool| if ready { None } else { Some(m::Command::Local) },
        receive: |_: bool, _: m::Event| true,
        vote: |ready: bool| ready,
    }
}

pub open spec fn endpoints_agree<Z, D: Hash, P: Primitives, B, C, G, K, Q, V>(
    game: Experiment<P, B, C, G, K, Q, V>, policy: aux::Policy<Z, Q, V>, tape: Z,
    test: aux::Test<Z, Q, V>, start: aux::State<B, C, G, K>, h: aux::History<Q, V>, depth: nat,
) -> bool
{
    let end = det::end(aux::next::<D, _, _, _, _, _, _, _>(game.runtime, game.authority), policy, tape, start, h, depth);
    let cursor = end.0.packet.cursor;
    &&& original_boundary(ordinary::driver::<D, _, _, _, _>(game.runtime), cursor)
    &&& test(tape, end.1) == ordinary::vote(game.runtime, cursor.state.local)
}

pub proof fn same_scored_vote<Z, D: Hash, P: Primitives, B, C, G, K, Q, V>(
    game: Experiment<P, B, C, G, K, Q, V>, policy: aux::Policy<Z, Q, V>, tape: Z,
    test: aux::Test<Z, Q, V>, start: aux::State<B, C, G, K>, h: aux::History<Q, V>, depth: nat,
)
    requires aux::scheduled::<_, D, _, _, _, _, _, _, _>(
            game.runtime, game.authority, policy, tape, start, h, depth),
        causal::external_history(aux::project(h)) == causal::packet_history(start.packet.cursor.state.local.history),
        endpoints_agree::<_, D, _, _, _, _, _, _, _>(game, policy, tape, test, start, h, depth),
    ensures ({
        let update = aux::next::<D, _, _, _, _, _, _, _>(game.runtime, game.authority);
        let driver = ordinary::driver::<D, _, _, _, _>(game.runtime);
        let cursor = start.packet.cursor;
        &&& det::vote(update, policy, tape, test, start, h, depth)
            == (driver.vote)(m::run(start.packet.channels, driver, cursor.state, cursor.remaining))
    }),
{
    let update = aux::next::<D, _, _, _, _, _, _, _>(game.runtime, game.authority);
    let end = det::end(update, policy, tape, start, h, depth);
    let cursor = start.packet.cursor;
    let consumed = (cursor.remaining - end.0.packet.cursor.remaining) as nat;
    let driver = ordinary::driver::<D, _, _, _, _>(game.runtime);
    aux::stopped::<_, D, _, _, _, _, _, _, _>(game.runtime, game.authority, policy, tape, start, h, depth);
    full_endpoint(start.packet.channels, driver, cursor, consumed, end.0.packet.cursor);
}

pub open spec fn map_start<N: noise::Primitives, P: Primitives, L, Z, X, B, C, G, K, Q, V>(
    game: Experiment<P, B, C, G, K, Q, V>, population: Population<X, L, Z, K>, bit: bool,
) -> rate::MapStart<(w::Rows, X), L, aux::State<B, C, G, K>, Z>
{
    |x: (w::Rows, X)| {
        let (left, auxiliary, tape) = (population.exterior)(x);
        let packet = causal_join::model_start::<N, _, _, _>(game.roster, x.0, bit, game.initial, game.fuel);
        (left, aux::State { packet, auxiliary }, tape)
    }
}

pub open spec fn covered_arm<N: noise::Primitives, D: Hash, P: Primitives, L, Z, X, B, C, G, K, Q, V>(
    game: Experiment<P, B, C, G, K, Q, V>, population: Population<X, L, Z, K>, bit: bool,
    arm: Arm<L, Z, B, C, G, K, Q, V>, policy: aux::Policy<Z, Q, V>, test: aux::Test<Z, Q, V>,
) -> bool
{
    let base = pop::rows(hybrid::laws(game.roster));
    let rows = raw::paired(base, population.kernel);
    let map = map_start::<N, _, _, _, _, _, _, _, _, _, _>(game, population, bit);
    let update = aux::next::<D, _, _, _, _, _, _, _>(game.runtime, game.authority);
    &&& raw::balanced(base, population.kernel, population.copies)
    &&& arm.starts == rate::starts(rows, map)
    &&& arm.system.right == det::repeated(update, arm.width)
    &&& causal::external_history(aux::project(arm.history)) == causal::packet_history(game.initial.history)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> ({
        let s = rate::setup(rows[i], map);
        &&& aux::scheduled::<_, D, _, _, _, _, _, _, _>(
            game.runtime, game.authority, policy, s.tape, s.right, arm.history, arm.depth)
        &&& endpoints_agree::<_, D, _, _, _, _, _, _, _>(
            game, policy, s.tape, test, s.right, arm.history, arm.depth)
    })
}

pub proof fn roster_realized<N: noise::Primitives, D: Hash, P: Primitives, L, Z, X, B, C, G, K, Q, V>(
    game: Experiment<P, B, C, G, K, Q, V>, population: Population<X, L, Z, K>, bit: bool,
    arm: Arm<L, Z, B, C, G, K, Q, V>, policy: aux::Policy<Z, Q, V>, test: aux::Test<Z, Q, V>,
)
    requires covered_arm::<N, D, _, _, _, _, _, _, _, _, _, _>(game, population, bit, arm, policy, test),
    ensures ({
        let map = map_start::<N, _, _, _, _, _, _, _, _, _, _>(game, population, bit);
        let driver = ordinary::driver::<D, _, _, _, _>(game.runtime);
        rate::realizes::<N, _, _, _, _, _, _, _, _>(
            arm, population.kernel, map, population.copies, policy, test,
            game.roster, driver, game.initial, game.fuel, bit)
    }),
{
    let rows = raw::paired(pop::rows(hybrid::laws(game.roster)), population.kernel);
    let map = map_start::<N, _, _, _, _, _, _, _, _, _, _>(game, population, bit);
    let driver = ordinary::driver::<D, _, _, _, _>(game.runtime);
    let update = aux::next::<D, _, _, _, _, _, _, _>(game.runtime, game.authority);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let s = rate::setup(rows[i], map);
        let v = law::volume(arm.width, arm.depth);
        host::votes(arm.system.right, policy, s.tape, test, s.right, arm.history, arm.width, arm.depth)
            == v * rate::original_vote::<N, _>(game.roster, driver, game.initial, game.fuel, bit, rows[i].0.0)
    }) by {
        let s = rate::setup(rows[i], map);
        let roster_row = rows[i].0.0;
        causal_join::retains_orientation::<N, _, _, _>(game.roster, roster_row, bit, game.initial, game.fuel);
        same_scored_vote::<_, D, _, _, _, _, _, _, _>(game, policy, s.tape, test, s.right, arm.history, arm.depth);
        det::repeated_tally(update, policy, s.tape, test, s.right, arm.history, arm.width, arm.depth);
        let cut = s.right.packet.cursor;
        let yes = (driver.vote)(m::run(s.right.packet.channels, driver, cut.state, cut.remaining));
        let v = law::volume(arm.width, arm.depth);
        assert(rate::original_vote::<N, _>(game.roster, driver, game.initial, game.fuel, bit, roster_row) == w::value(yes));
        assert(v * w::value(yes) == if yes { v } else { 0nat }) by(nonlinear_arith)
            requires w::value(yes) == if yes { 1nat } else { 0nat };
    }
}

pub proof fn roster_rate<N: noise::Primitives, D: Hash, P: Primitives, L, Z, X, B, C, G, K, Q, V>(
    game: Experiment<P, B, C, G, K, Q, V>, population: Population<X, L, Z, K>, bit: bool,
    arm: Arm<L, Z, B, C, G, K, Q, V>, policy: aux::Policy<Z, Q, V>, test: aux::Test<Z, Q, V>,
)
    requires covered_arm::<N, D, _, _, _, _, _, _, _, _, _, _>(game, population, bit, arm, policy, test),
    ensures ({
        let c = combined::counts(arm, policy, test);
        let driver = ordinary::driver::<D, _, _, _, _>(game.runtime);
        let score = hybrid::score::<N, _>(game.roster, seq![], driver, game.initial, game.fuel, bit);
        c.modeled * support::mass(hybrid::laws(game.roster)) == score * c.total
    }),
{
    let map = map_start::<N, _, _, _, _, _, _, _, _, _, _>(game, population, bit);
    let driver = ordinary::driver::<D, _, _, _, _>(game.runtime);
    roster_realized::<N, D, _, _, _, _, _, _, _, _, _, _>(game, population, bit, arm, policy, test);
    rate::rate::<N, _, _, _, _, _, _, _, _>(
        arm, population.kernel, map, population.copies, policy, test,
        game.roster, driver, game.initial, game.fuel, bit);
}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, Z, X, Y, B, C, G, K, Q, V>(
    game: Experiment<P, B, C, G, K, Q, V>,
    left: Population<X, L, Z, K>, right: Population<Y, R, Z, K>,
    real_arm: Arm<L, Z, B, C, G, K, Q, V>, ideal_arm: Arm<R, Z, B, C, G, K, Q, V>,
    real_reserve: Reserve<L, B, C, G, K, Q, V>, ideal_reserve: Reserve<R, B, C, G, K, Q, V>,
    policy: aux::Policy<Z, Q, V>, test: aux::Test<Z, Q, V>, precision: nat, caps: Seq<nat>,
)
    requires branch::arm_certificate(real_arm, real_reserve, policy, test),
        branch::arm_certificate(ideal_arm, ideal_reserve, policy, test),
        covered_arm::<N, D, _, _, _, _, _, _, _, _, _, _>(game, left, true, real_arm, policy, test),
        covered_arm::<N, D, _, _, _, _, _, _, _, _, _, _>(game, right, false, ideal_arm, policy, test),
        precision > 0, support::mass(hybrid::laws(game.roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(
            game.roster, seq![], ordinary::driver::<D, _, _, _, _>(game.runtime),
            game.initial, game.fuel, precision, caps),
    ensures ({
        let driver = ordinary::driver::<D, _, _, _, _>(game.runtime);
        let packet = rate::packet::<N, _>(game.roster, driver, game.initial, game.fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, policy, test);
        let b = branch::counts(ideal_arm, ideal_reserve, policy, test);
        &&& combined::compatible(a, b, packet)
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
    }),
{
    roster_rate::<N, D, _, _, _, _, _, _, _, _, _, _>(game, left, true, real_arm, policy, test);
    roster_rate::<N, D, _, _, _, _, _, _, _, _, _, _>(game, right, false, ideal_arm, policy, test);
    let driver = ordinary::driver::<D, _, _, _, _>(game.runtime);
    hybrid::sensitive::telescope::<N, _>(game.roster, seq![], driver, game.initial, game.fuel, precision, caps);
    let packet = rate::packet::<N, _>(game.roster, driver, game.initial, game.fuel, precision, caps);
    assert(combined::distance(packet.precision * packet.ideal, packet.precision * packet.real)
        == traffic::dist(packet.precision * packet.ideal, packet.precision * packet.real));
    branch::application(real_arm, ideal_arm, real_reserve, ideal_reserve, policy, test, packet);
}

}
