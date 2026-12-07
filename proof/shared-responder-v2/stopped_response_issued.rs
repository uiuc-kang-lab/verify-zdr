//! The ordinary issued-game cost at a common joint setup, with full-history accounting on both exterior arms.
use super::*;
use confined_boundary::client;
use owned_application::Checkpoint as RealCheckpoint;
use committed_application::Checkpoint;
use crate::interleaved_game::*;
use crate::checked_packet_expression as issued_expression;
use crate::packet_math::{Assignment,epsilon,signed};
use crate::shared_bit::{Finish,accepts,identical_law};
use confined_boundary::receipt_channel_hybrid::guess;
use crate::stopped_response_game as sg;
use handoff_calibration::stopped_response_population as empirical;

verus! {
pub proof fn stopped_issued_application_bound<
    P:PublicPort,G:PacketDevice,J:PacketDevice<Query=Q<G>,Answer=Out<G>>,
    S,C,F,I,K,T,M,Z,U,A,D,B,Directive,Release,
    LC:client::Primitives, LH:RealCheckpoint, LK:Checkpoint, RC:client::Primitives, RH:RealCheckpoint, RK:Checkpoint
>(
    notify:Notify<P>, direct_observe:Observe<P,S>, deployed:App<P,S,C,U,A>,
    sim_observe:Observe<P,I>, propose:Propose<I,A,T,Directive>,
    functionality:Functionality<(R<P>,F),U,A,Directive,K,Release>, publish:Publish<I,A,Directive,Release,T,V<P>>,
    learn:Observe<P,M>, plan:PlanStep<P,G,M,U,A,D,B>, finish:Finish<B,Out<G>,M,V<P>>,
    left:Law<Paired<P,S,GameLocal<G,M>,C,D,U,A>>,
    right:Law<Paired<P,(F,I),GameLocal<J,M>,(K,T),D,U,A>>,
    real_trials:Law<Trial<State<P,S>,C,V<P>,U,Move<P,A>>>,
    ideal_trials:Law<Trial<State<P,(F,I)>,(K,T),V<P>,U,Move<P,A>>>,
    common:Law<Setup<P,M,Z,D,U,A>>, init_g:spec_fn(Z)->GS<G>, init_j:spec_fn(Z)->GS<J>,
    forward:Assignment, reverse:Assignment, cap:Assignment,
    lp:sg::Projection<V<P>>, rp:sg::Projection<V<P>>,
    lorder:sg::Orientation,rorder:sg::Orientation,
    left_window:empirical::Window,right_window:empirical::Window,
    left_journals:sg::JournalLink<Paired<P,S,GameLocal<G,M>,C,D,U,A>,LH,LK>,
    right_journals:sg::JournalLink<Paired<P,(F,I),GameLocal<J,M>,(K,T),D,U,A>,RH,RK>,
)
    requires weight(common)>0, forward.covered_by(cap), reverse.covered_by(cap),
        cap.counts.len()==10, cap.nums.len()==59,
        identical_law(pushforward(left,|p| ltrial(p)),real_trials),
        identical_law(pushforward(right,|p| ltrial(p)),ideal_trials),
        identical_law(pushforward(left,|p| rtrial(p)),fixed_arm::<P,G,M,Z,D,U,A>(common,init_g)),
        identical_law(pushforward(right,|p| rtrial(p)),fixed_arm::<P,J,M,Z,D,U,A>(common,init_j)),
        ({
            let w=weight(common);
            let x=accepts(game::<P,G,M,U,A,D,B>(notify,learn,plan,finish),fixed_arm::<P,G,M,Z,D,U,A>(common,init_g));
            let y=accepts(game::<P,J,M,U,A,D,B>(notify,learn,plan,finish),fixed_arm::<P,J,M,Z,D,U,A>(common,init_j));
            &&& signed(guess(x,y,w),guess(y,x,w),w,issued_expression::reported(forward.counts,forward.nums),forward.den)
            &&& signed(guess(y,x,w),guess(x,y,w),w,issued_expression::reported(reverse.counts,reverse.nums),reverse.den)
        }),
    ensures ({
        let w=weight(common);
        let e=epsilon(w,issued_expression::reported(cap.counts,cap.nums),cap.den);
        let source_arm=mixed::<P,S,C,U,A>(false,notify,direct_observe,deployed);
        let io=ideal_observe::<P,F,I>(sim_observe);
        let ia=ideal_app::<P,F,I,K,T,U,A,Directive,Release>(propose,functionality,publish);
        let ideal=mixed::<P,(F,I),(K,T),U,A>(true,notify,io,ia);
        let g=game::<P,G,M,U,A,D,B>(notify,learn,plan,finish);
        let j=game::<P,J,M,U,A,D,B>(notify,learn,plan,finish);
        let la=sg::attachments::<LC,LH,LK,_>(left_journals,lorder);
        let ra=sg::attachments::<RC,RH,RK,_>(right_journals,rorder);
        let lc=|p|sg::classify(source_arm,g,lp,la,p);
        let rc=|p|sg::classify(ideal,j,rp,ra,p);
        let exterior=sg::budget(left,lc)+sg::budget(right,rc);
        let ls=sg::retained(left,left_journals); let rs=sg::retained(right,right_journals);
        let misses=empirical::misses::<LC,LH,LK>(left_window,ls)+empirical::misses::<RC,RH,RK>(right_window,rs);
        let empty=empirical::empty_matches::<LC,LH,LK>(left_window,ls)+empirical::empty_matches::<RC,RH,RK>(right_window,rs);
        let remaining=empirical::residual::<LC,LH,LK>(left_window,ls)+empirical::residual::<RC,RH,RK>(right_window,rs);
        let residual=sg::mass(left,lc,sg::Category::Residual)+sg::mass(right,rc,sg::Category::Residual);
        let x=accepts(source_arm,real_trials); let y=accepts(ideal,ideal_trials);
        &&& weight(real_trials)==w && weight(ideal_trials)==w && e<=w
        &&& sg::budget(left,lc)<=w && sg::budget(right,rc)<=w
        &&& x<=y+exterior+e && y<=x+exterior+e
        &&& x<=y+misses+empty+remaining+residual+e && y<=x+misses+empty+remaining+residual+e
    }),
{
    let rel=|l:R<P>,r:R<P>,h:H<P>|same_replies::<P>(notify,l,r,h);
    equality_preserves::<P>(notify);
    assert(preserves::<P>(rel,notify));
    issued_application_bound::<P,G,J,S,C,F,I,K,T,M,Z,U,A,D,B,Directive,Release>(
        notify,direct_observe,deployed,sim_observe,propose,functionality,publish,
        learn,plan,finish,rel,rel,left,right,real_trials,ideal_trials,common,init_g,init_j,forward,reverse,cap);
    let w=weight(common);
    let e=epsilon(w,issued_expression::reported(cap.counts,cap.nums),cap.den);
    let source_arm=mixed::<P,S,C,U,A>(false,notify,direct_observe,deployed);
    let io=ideal_observe::<P,F,I>(sim_observe);
    let ia=ideal_app::<P,F,I,K,T,U,A,Directive,Release>(propose,functionality,publish);
    let ideal=mixed::<P,(F,I),(K,T),U,A>(true,notify,io,ia);
    let g=game::<P,G,M,U,A,D,B>(notify,learn,plan,finish);
    let j=game::<P,J,M,U,A,D,B>(notify,learn,plan,finish);
    covers_loss::<P,S,GameLocal<G,M>,C,D,U,A>(rel,notify,direct_observe,packet_observe::<P,G,M>(learn),
        deployed,packet_app::<P,G,M,U,A,D,B>(plan,finish),false,true,left);
    covers_loss::<P,(F,I),GameLocal<J,M>,(K,T),D,U,A>(rel,notify,io,packet_observe::<P,J,M>(learn),
        ia,packet_app::<P,J,M,U,A,D,B>(plan,finish),true,true,right);
    let la=sg::attachments::<LC,LH,LK,_>(left_journals,lorder);
    let ra=sg::attachments::<RC,RH,RK,_>(right_journals,rorder);
    sg::partition(source_arm,g,left,lp,la);
    sg::partition(ideal,j,right,rp,ra);
    sg::accounted_cost::<LC,LH,LK,_,_,_,_,_,_,_>(source_arm,g,left,lp,left_journals,lorder);
    sg::accounted_cost::<RC,RH,RK,_,_,_,_,_,_,_>(ideal,j,right,rp,right_journals,rorder);
    empirical::empirical::<LC,LH,LK>(left_window,sg::retained(left,left_journals));
    empirical::empirical::<RC,RH,RK>(right_window,sg::retained(right,right_journals));
}
}
