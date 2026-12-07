//! Attach an exact original packet comparison to both selected optional-ticket arms.
use crate::{gap, host_composition as combined, hybrid, native_scored as native,
    optional_application as app, optional_arm as arm, packet_distance as histogram,
    packet_views, population as pop, prepending_terminal as terminal, raw_application as raw,
    serial_timing as serial, substitution as sub, timing_session as timed, direct_receive as direct};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support};
use vstd::prelude::*;

verus! {

pub struct Bound {
    pub real: combined::Counts,
    pub ideal: combined::Counts,
    pub packet: combined::Packet,
    pub real_uncovered: nat,
    pub ideal_uncovered: nat,
}

pub open spec fn bounded(result: Bound) -> bool {
    let scale = (result.packet.precision * result.packet.roster) as int;
    let score = combined::score(result.real,result.ideal);
    let allowance = gap::numerator(result.real,result.ideal,result.packet,
        result.real_uncovered,result.ideal_uncovered);
    &&& combined::covered(result.real) &&& combined::covered(result.ideal)
    &&& scale * score <= allowance &&& -scale * score <= allowance
}

pub open spec fn original_packet<N:noise::Primitives,S,Z,A,H,E>(
    game:crate::typed_application::Experiment<S,Z,A,H,E>, packet:combined::Packet,
) -> bool {
    &&& combined::middle(packet)
    &&& packet.roster == support::mass(hybrid::laws(game.roster))
    &&& packet.real == hybrid::score::<N,S>(game.roster,seq![],game.driver,game.initial,game.fuel,true)
    &&& packet.ideal == hybrid::score::<N,S>(game.roster,seq![],game.driver,game.initial,game.fuel,false)
}

pub open spec fn original_allowance<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    p:timed::Setup<P,B,C,G,K,Q,V,Z>, stops:terminal::Source<Q,V>,
    game:app::Game<B,C,G,K,Q,V,Z>, real_arm:app::Arm<L,M,Q,V>, ideal_arm:app::Arm<R,I,Q,V>,
    real_cuts:app::Attachment<X,L,M,serial::Session<B,C,G,K,Q,V>,Z,Q,V>,
    ideal_cuts:app::Attachment<Y,R,I,serial::Session<B,C,G,K,Q,V>,Z,Q,V>,
    packet:combined::Packet,
) -> Bound {
    let base = pop::rows(hybrid::laws(game.roster));
    let real_rows = raw::paired(base,real_cuts.kernel);
    let ideal_rows = raw::paired(base,ideal_cuts.kernel);
    let real_covered = app::terminal_covered::<N,D,P,X,B,C,G,K,Q,V,Z>(p,stops,game,real_cuts.claimed,true);
    let ideal_covered = app::terminal_covered::<N,D,P,Y,B,C,G,K,Q,V,Z>(p,stops,game,ideal_cuts.claimed,false);
    Bound {
        real: arm::counts(real_arm,real_rows,real_cuts.map,game.policy,game.test),
        ideal: arm::counts(ideal_arm,ideal_rows,ideal_cuts.map,game.policy,game.test),
        packet,
        real_uncovered: arm::allowance(real_rows,real_covered,real_arm.width,real_arm.depth,packet.roster),
        ideal_uncovered: arm::allowance(ideal_rows,ideal_covered,ideal_arm.width,ideal_arm.depth,packet.roster),
    }
}

pub proof fn compose<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    p:timed::Setup<P,B,C,G,K,Q,V,Z>, boundary:serial::Source<Q,V>, returns:direct::Source<Q,V>,
    stops:terminal::Source<Q,V>, roster:hybrid::Roster,
    body:native::Body<B,C,G,K,Q,V>, epoch:nat, address:nat, fuel:nat,
    real_arm:app::Arm<L,M,Q,V>, ideal_arm:app::Arm<R,I,Q,V>,
    real_cuts:app::Attachment<X,L,M,serial::Session<B,C,G,K,Q,V>,Z,Q,V>,
    ideal_cuts:app::Attachment<Y,R,I,serial::Session<B,C,G,K,Q,V>,Z,Q,V>,
    packet:combined::Packet,
)
    requires ({
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
        &&& original_packet::<N,_,_,_,_,_>(game,packet)
        &&& app::qualifies::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,stops,game,real_arm,real_cuts,true)
        &&& app::qualifies::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,stops,game,ideal_arm,ideal_cuts,false)
    }),
    ensures ({
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
        bounded(original_allowance::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
            p,stops,game,real_arm,ideal_arm,real_cuts,ideal_cuts,packet))
    }),
{
    hide(app::terminal_covered);
    let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
    let real_covered = app::terminal_covered::<N,D,P,X,B,C,G,K,Q,V,Z>(p,stops,game,real_cuts.claimed,true);
    let ideal_covered = app::terminal_covered::<N,D,P,Y,B,C,G,K,Q,V,Z>(p,stops,game,ideal_cuts.claimed,false);
    arm::attached::<N,_,_,_,_,_,_,_,_>(real_arm,real_cuts.kernel,real_cuts.map,real_cuts.copies,
        real_cuts.guides,real_covered,game,game.roster,game.initial,game.fuel,true);
    arm::attached::<N,_,_,_,_,_,_,_,_>(ideal_arm,ideal_cuts.kernel,ideal_cuts.map,ideal_cuts.copies,
        ideal_cuts.guides,ideal_covered,game,game.roster,game.initial,game.fuel,false);
    let result = original_allowance::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        p,stops,game,real_arm,ideal_arm,real_cuts,ideal_cuts,packet);
    gap::combine(result.real,result.ideal,packet,result.real_uncovered,result.ideal_uncovered);
    assert(bounded(result));
}

pub proof fn selected_histogram<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    fixed:histogram::Fixed<P,B,C,G,K,Q,V,Z>, test:sub::Test<Z,Q,V>,
    keys:Seq<packet_views::Journal<Q,V>>, precision:nat,
    real_arm:app::Arm<L,M,Q,V>, ideal_arm:app::Arm<R,I,Q,V>,
    real_cuts:app::Attachment<X,L,M,serial::Session<B,C,G,K,Q,V>,Z,Q,V>,
    ideal_cuts:app::Attachment<Y,R,I,serial::Session<B,C,G,K,Q,V>,Z,Q,V>,
)
    requires histogram::covered_packet::<N,D,_,_,_,_,_,_,_,_>(fixed,keys), precision > 0,
        support::worker_mass(fixed.worker.start.law) > 0,
        ({
            let p = sub::retest(fixed.setup,test);
            let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,fixed.boundary,fixed.returns,fixed.stops,
                seq![fixed.worker],fixed.body,fixed.epoch,fixed.address,fixed.fuel);
            &&& app::qualifies::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,fixed.stops,game,real_arm,real_cuts,true)
            &&& app::qualifies::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,fixed.stops,game,ideal_arm,ideal_cuts,false)
        }),
    ensures ({
        let p = sub::retest(fixed.setup,test);
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,fixed.boundary,fixed.returns,fixed.stops,
            seq![fixed.worker],fixed.body,fixed.epoch,fixed.address,fixed.fuel);
        let units = histogram::units(histogram::packet_histogram::<N,D,_,_,_,_,_,_,_,_>(fixed,keys));
        let packet = histogram::packet::<N,D,_,_,_,_,_,_,_,_>(fixed,test,precision,units);
        &&& packet.fee == precision * units
        &&& packet.roster == support::worker_mass(fixed.worker.start.law)
        &&& bounded(original_allowance::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
            p,fixed.stops,game,real_arm,ideal_arm,real_cuts,ideal_cuts,packet))
    }),
{
    let units = histogram::units(histogram::packet_histogram::<N,D,_,_,_,_,_,_,_,_>(fixed,keys));
    let packet = histogram::packet::<N,D,_,_,_,_,_,_,_,_>(fixed,test,precision,units);
    histogram::original_middle::<N,D,_,_,_,_,_,_,_,_>(fixed,keys,test,precision);
    compose::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(sub::retest(fixed.setup,test),fixed.boundary,fixed.returns,
        fixed.stops,seq![fixed.worker],fixed.body,fixed.epoch,fixed.address,fixed.fuel,
        real_arm,ideal_arm,real_cuts,ideal_cuts,packet);
}

} // verus!
