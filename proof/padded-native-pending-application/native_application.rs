//! Score the native physical pending adapter in the actual V2 packet law.
use crate::{auxiliary as aux, branch, host_composition as combined, hybrid, native_scored as native,
    session_application as cuts, typed_application as typed};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, two};
use vstd::prelude::*;

verus! {

pub type State<B, C, G, K, Q, V> = native::State<native::Body<B, C, G, K, Q, V>>;
pub type Game<B, C, G, K, Q, V, Z> = typed::Experiment<
    State<B, C, G, K, Q, V>, Z, aux::Action<native::Request<Q>>, aux::Public<native::Notice<V>>, aux::Private,
>;
pub type Arm<L, S, Z, Q, V> = cuts::Arm<L, S, Z, native::Request<Q>, native::Notice<V>>;
pub type Reserve<L, S, Q, V> = cuts::Reserve<L, S, native::Request<Q>, native::Notice<V>>;

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>,
    pace: native::Pace<Z, Q, V>, outer: native::Policy<Z, Q, V>,
    enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>, fuel: nat,
) -> Game<B, C, G, K, Q, V, Z> {
    typed::Experiment {
        roster,
        initial: native::State { body, outstanding: None },
        fuel,
        driver: native::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish),
        journal: |s: State<B, C, G, K, Q, V>| s.body.history,
        policy: outer,
        test: p.test,
    }
}

pub proof fn exact_experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>,
    pace: native::Pace<Z, Q, V>, outer: native::Policy<Z, Q, V>,
    enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>, fuel: nat,
)
    ensures ({
        let game = experiment::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, roster, body, fuel);
        &&& game.initial == (native::State { body, outstanding: None })
        &&& game.driver == native::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish)
        &&& game.policy == outer && game.test == p.test
        &&& game.fuel == fuel && game.roster == roster
    }),
{}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, B, C, G, K, Q, V, Z>(
    p: native::Setup<P, B, C, G, K, Q, V, Z>, work: native::Work<Z, Q, V>,
    pace: native::Pace<Z, Q, V>, outer: native::Policy<Z, Q, V>,
    enter: native::Enter<K, Q, V>, finish: native::Return<K, Q, V>,
    roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>, fuel: nat,
    real_arm: Arm<L, State<B, C, G, K, Q, V>, Z, Q, V>, ideal_arm: Arm<R, State<B, C, G, K, Q, V>, Z, Q, V>,
    real_population: cuts::Population<X, L>, ideal_population: cuts::Population<Y, R>,
    real_reserve: Reserve<L, State<B, C, G, K, Q, V>, Q, V>,
    ideal_reserve: Reserve<R, State<B, C, G, K, Q, V>, Q, V>,
    precision: nat, caps: Seq<nat>,
)
    requires
        branch::arm_certificate(real_arm, real_reserve, outer, p.test),
        branch::arm_certificate(ideal_arm, ideal_reserve, outer, p.test),
        cuts::covered::<N, _, _, _, _, _, _>(experiment::<D, _, _, _, _, _, _, _, _>(
            p, work, pace, outer, enter, finish, roster, body, fuel), real_arm, real_population, p.tape, true),
        cuts::covered::<N, _, _, _, _, _, _>(experiment::<D, _, _, _, _, _, _, _, _>(
            p, work, pace, outer, enter, finish, roster, body, fuel), ideal_arm, ideal_population, p.tape, false),
        precision > 0, support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(roster, seq![],
            native::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish),
            native::State { body, outstanding: None }, fuel, precision, caps),
    ensures ({
        let driver = native::driver::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish);
        let packet = rate::packet::<N, _>(roster, driver, native::State { body, outstanding: None },
            fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, outer, p.test);
        let b = branch::counts(ideal_arm, ideal_reserve, outer, p.test);
        &&& combined::compatible(a, b, packet)
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
    }),
{
    let game = experiment::<D, _, _, _, _, _, _, _, _>(p, work, pace, outer, enter, finish, roster, body, fuel);
    cuts::covered_cuts::<N, _, _, _, _, _, _>(game, real_arm, real_population, p.tape, true);
    cuts::covered_cuts::<N, _, _, _, _, _, _>(game, ideal_arm, ideal_population, p.tape, false);
    typed::application::<N, _, _, _, _, _, _, _, _, _, _, _>(game, real_arm, ideal_arm,
        cuts::cuts::<N, _, _, _, _, _, _>(game, real_population, p.tape, true),
        cuts::cuts::<N, _, _, _, _, _, _>(game, ideal_population, p.tape, false),
        real_reserve, ideal_reserve, precision, caps);
}

} // verus!
