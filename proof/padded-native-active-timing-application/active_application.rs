//! Score authorized control observations within the timing-aware V2 application.
use crate::{active_timing as active, branch, gap, host_composition as combined, hybrid,
    native_scored as native, partial_application as partial, timing_session as timed,
};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, two, workers as w};
use vstd::prelude::*;

verus! {

use crate::timing_application::{Arm, ArmCuts, Reserve, covers};

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, X, Y, M, I, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P, B, C, G, K, Q, V, Z>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, fuel: nat,
    real_arm: Arm<L, M, Z, Q, V>, ideal_arm: Arm<R, I, Z, Q, V>,
    real_cuts: ArmCuts<X, L, M, timed::Session<B, C, G, K, Q, V>, Z, Q, V>,
    ideal_cuts: ArmCuts<Y, R, I, timed::Session<B, C, G, K, Q, V>, Z, Q, V>,
    real_covered: spec_fn((w::Rows, X)) -> bool, ideal_covered: spec_fn((w::Rows, Y)) -> bool,
    real_reserve: Reserve<L, M, Q, V>, ideal_reserve: Reserve<R, I, Q, V>, precision: nat, caps: Seq<nat>,
)
    requires
        branch::arm_certificate(real_arm, real_reserve, p.policy, p.test),
        branch::arm_certificate(ideal_arm, ideal_reserve, p.policy, p.test),
        covers::<N, _, _, _, _, _, _, _, _, _, _>(
            active::experiment::<D, _, _, _, _, _, _, _, _>(p, roster, body, fuel),
            real_arm, real_cuts, real_covered, true),
        covers::<N, _, _, _, _, _, _, _, _, _, _>(
            active::experiment::<D, _, _, _, _, _, _, _, _>(p, roster, body, fuel),
            ideal_arm, ideal_cuts, ideal_covered, false),
        precision > 0, support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(roster, seq![], active::driver::<D, _, _, _, _, _, _, _, _>(p),
            timed::initial(body), fuel, precision, caps),
    ensures ({
        let game = active::experiment::<D, _, _, _, _, _, _, _, _>(p, roster, body, fuel);
        let driver = active::driver::<D, _, _, _, _, _, _, _, _>(p);
        let packet = rate::packet::<N, _>(roster, driver, timed::initial(body), fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, p.policy, p.test);
        let b = branch::counts(ideal_arm, ideal_reserve, p.policy, p.test);
        let budget = gap::numerator(a, b, packet,
            partial::slack(game, real_arm, real_cuts, real_covered),
            partial::slack(game, ideal_arm, ideal_cuts, ideal_covered));
        &&& game.initial.base.inner.outstanding.is_none() && game.initial.base.last_sample.is_none()
        &&& game.driver == driver && game.policy == p.policy && game.test == p.test
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= budget
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= budget
    }),
{
    let game = active::experiment::<D, _, _, _, _, _, _, _, _>(p, roster, body, fuel);
    timed::clean_initial(body);
    partial::application::<N, _, _, _, _, _, _, _, _, _, _, _>(game, real_arm, ideal_arm,
        real_cuts, ideal_cuts, real_covered, ideal_covered, real_reserve, ideal_reserve, precision, caps);
}

} // verus!
