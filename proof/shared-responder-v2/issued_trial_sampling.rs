//! Four finite trial laws for the issued stopped application comparison.
//! The random-tape permutations are proof couplings. Each observer and
//! execution still runs on its own trial with its original marginal.
use super::*;
use crate::causal_coin_tree::{fair,Tape};
use crate::trial_sampling::{self as sampling,Horizon,Observer,Policy,Sampling};
use crate::interleaved_game::*;
use crate::shared_bit::{accepts,identical_law,Finish};
use crate::packet_math::{Assignment,epsilon,signed};
use crate::checked_packet_expression as issued_expression;
use crate::stopped_response_game as sg;
use handoff_calibration::stopped_response_population as empirical;
use owned_application::Checkpoint as RealCheckpoint;
use committed_application::Checkpoint;
use confined_boundary::{client,receipt_channel_hybrid::guess};

verus! {

pub type Sampler<P,E,S,C> = Sampling<E,State<P,S>,C>;
pub type Strategy<P,E,U,A> = Observer<E,V<P>,U,Move<P,A>>;

/// Initialize only the packet device's private state. Per-round randomness
/// continues to come from the original bounded-prefix draw in the common setup.
pub open spec fn device<P:PublicPort,G:PacketDevice,E,M,Z,D>(
    base:Sampler<P,E,(M,Z,nat),D>, init:spec_fn(Z)->GS<G>,
)->Sampler<P,E,GameLocal<G,M>,D> {
    Sampling {
        initial:|e:E| {
            let (r,(m,z,n),count)=(base.initial)(e);
            (r,(m,init(z),n),count)
        },
        draw:base.draw,
    }
}

proof fn compose<X,Y,T>(rows:Law<X>,f:spec_fn(X)->Y,g:spec_fn(Y)->T,h:spec_fn(X)->T)
    requires forall|x:X| #[trigger] h(x)==g(f(x)),
    ensures pushforward(pushforward(rows,f),g)==pushforward(rows,h),
    decreases rows.len(),
{
    if rows.len()>0 {
        let pre=rows.drop_last();compose(pre,f,g,h);
        let u=pushforward(rows,f);
        assert(u.drop_last() =~= pushforward(pre,f));
        assert(u.last()==(f(rows.last().0),rows.last().1));
    }
}

pub proof fn initialized_trials<P:PublicPort,G:PacketDevice,E,M,Z,D,U,A>(
    base:Sampler<P,E,(M,Z,nat),D>,init:spec_fn(Z)->GS<G>,obs:Strategy<P,E,U,A>,h:Horizon,setup:Law<E>,
)
    ensures sampling::trials(device::<P,G,E,M,Z,D>(base,init),obs,h,setup)==
        fixed_arm::<P,G,M,Z,D,U,A>(sampling::trials(base,obs,h,setup),init),
{
    let local=device::<P,G,E,M,Z,D>(base,init);
    let before=|v:(E,Tape)|sampling::sample(base,obs,h,v.0,v.1);
    let after=|v:(E,Tape)|sampling::sample(local,obs,h,v.0,v.1);
    let start=|t:Setup<P,M,Z,D,U,A>|initialize::<P,G,M,Z,D,U,A>(t,init);
    assert forall|v:(E,Tape)| #[trigger] after(v)==start(before(v)) by {
        fixed_inputs::<P,G,M,Z,D,U,A>(before(v),init);
    }
    compose(sampling::tickets(setup,h.bits()),before,start,after);
}

/// One exterior column and its unmodified game column. The mask is causal
/// and may depend on the common setup. It is never passed to the online host.
pub open spec fn exterior<P:PublicPort,G:PacketDevice,E,M,Z,S,C,D,U,A>(
    outer:Sampler<P,E,S,C>,base:Sampler<P,E,(M,Z,nat),D>,init:spec_fn(Z)->GS<G>,
    obs:Strategy<P,E,U,A>,mask:Policy<E>,h:Horizon,setup:Law<E>,
)->Law<Paired<P,S,GameLocal<G,M>,C,D,U,A>> {
    sampling::pairs(outer,device::<P,G,E,M,Z,D>(base,init),obs,mask,h,setup)
}

/// When the fresh bit prefixes match, all in-round inputs through k agree
/// for both exterior pairings, with their separate masks. The game column
/// in either pairing retains precisely the common, untransformed round tape.
pub proof fn online_columns<P:PublicPort,G:PacketDevice,J:PacketDevice,E,M,Z,S,F,I,C,K,T,D,U,A>(
    source:Sampler<P,E,S,C>,ideal:Sampler<P,E,(F,I),(K,T)>,base:Sampler<P,E,(M,Z,nat),D>,
    init_g:spec_fn(Z)->GS<G>,init_j:spec_fn(Z)->GS<J>,obs:Strategy<P,E,U,A>,
    left_mask:Policy<E>,right_mask:Policy<E>,h:Horizon,e:E,raw:Tape,more:Tape,k:nat,
)
    requires k<=h.rounds,raw.len()==h.bits(),more.len()==h.bits(),
        raw.take((k*h.bits_per_round) as int)==more.take((k*h.bits_per_round) as int),
    ensures ({
        let g=device::<P,G,E,M,Z,D>(base,init_g);let j=device::<P,J,E,M,Z,D>(base,init_j);
        let l=sampling::coupled(source,g,obs,left_mask,h,e,raw);
        let r=sampling::coupled(ideal,j,obs,right_mask,h,e,raw);
        &&& l.tape.take(k as int)==sampling::coupled(source,g,obs,left_mask,h,e,more).tape.take(k as int)
        &&& r.tape.take(k as int)==sampling::coupled(ideal,j,obs,right_mask,h,e,more).tape.take(k as int)
        &&& rtrial(l).tape==sampling::sample(base,obs,h,e,raw).tape
        &&& rtrial(r).tape==rtrial(l).tape
    }),
{
    let g=device::<P,G,E,M,Z,D>(base,init_g);let j=device::<P,J,E,M,Z,D>(base,init_j);
    sampling::online_columns(source,g,obs,left_mask,h,e,raw,more,k);
    sampling::online_columns(ideal,j,obs,right_mask,h,e,raw,more,k);
    let l=sampling::coupled(source,g,obs,left_mask,h,e,raw);
    let r=sampling::coupled(ideal,j,obs,right_mask,h,e,raw);
    assert(rtrial(l).tape =~= sampling::sample(base,obs,h,e,raw).tape);
    assert(rtrial(r).tape =~= rtrial(l).tape);
}

pub proof fn four_marginals<P:PublicPort,G:PacketDevice,J:PacketDevice,E,M,Z,S,F,I,C,K,T,D,U,A>(
    source:Sampler<P,E,S,C>,ideal:Sampler<P,E,(F,I),(K,T)>,base:Sampler<P,E,(M,Z,nat),D>,
    init_g:spec_fn(Z)->GS<G>,init_j:spec_fn(Z)->GS<J>,obs:Strategy<P,E,U,A>,
    left_mask:Policy<E>,right_mask:Policy<E>,h:Horizon,setup:Law<E>,
)
    ensures ({
        let left=exterior::<P,G,E,M,Z,S,C,D,U,A>(source,base,init_g,obs,left_mask,h,setup);
        let right=exterior::<P,J,E,M,Z,(F,I),(K,T),D,U,A>(ideal,base,init_j,obs,right_mask,h,setup);
        let common=sampling::trials(base,obs,h,setup);
        &&& identical_law(pushforward(left,|p|ltrial(p)),sampling::trials(source,obs,h,setup))
        &&& identical_law(pushforward(right,|p|ltrial(p)),sampling::trials(ideal,obs,h,setup))
        &&& identical_law(pushforward(left,|p|rtrial(p)),fixed_arm::<P,G,M,Z,D,U,A>(common,init_g))
        &&& identical_law(pushforward(right,|p|rtrial(p)),fixed_arm::<P,J,M,Z,D,U,A>(common,init_j))
        &&& weight(common)==weight(setup)*weight(fair(h.bits())) && weight(fair(h.bits()))>0
    }),
{
    let g=device::<P,G,E,M,Z,D>(base,init_g);let j=device::<P,J,E,M,Z,D>(base,init_j);
    sampling::marginals(source,g,obs,left_mask,h,setup);
    sampling::marginals(ideal,j,obs,right_mask,h,setup);
    initialized_trials::<P,G,E,M,Z,D,U,A>(base,init_g,obs,h,setup);
    initialized_trials::<P,J,E,M,Z,D,U,A>(base,init_j,obs,h,setup);
    sampling::ticket_weight(setup,h.bits());
    let raw=sampling::tickets(setup,h.bits());
    weighted_push(raw,|v:(E,Tape)|sampling::sample(base,obs,h,v.0,v.1),|_|1nat);
}

/// The stopped issued bound for these four constructed marginals.
/// The signed reduction and exterior discrepancy costs retain their original hypotheses.
pub proof fn sampled_stopped_bound<
    P:PublicPort,G:PacketDevice,J:PacketDevice<Query=Q<G>,Answer=Out<G>>,
    S,C,F,I,K,T,M,Z,U,A,D,B,Directive,Release,E,
    LC:client::Primitives, LH:RealCheckpoint, LK:Checkpoint, RC:client::Primitives, RH:RealCheckpoint, RK:Checkpoint
>(
    notify:Notify<P>, direct_observe:Observe<P,S>, deployed:App<P,S,C,U,A>,
    sim_observe:Observe<P,I>, propose:Propose<I,A,T,Directive>,
    functionality:Functionality<(R<P>,F),U,A,Directive,K,Release>, publish:Publish<I,A,Directive,Release,T,V<P>>,
    learn:Observe<P,M>, plan:PlanStep<P,G,M,U,A,D,B>, finish:Finish<B,Out<G>,M,V<P>>,
    source:Sampler<P,E,S,C>,function:Sampler<P,E,(F,I),(K,T)>,base:Sampler<P,E,(M,Z,nat),D>,
    init_g:spec_fn(Z)->GS<G>,init_j:spec_fn(Z)->GS<J>,obs:Strategy<P,E,U,A>,
    left_mask:Policy<E>,right_mask:Policy<E>,h:Horizon,setup:Law<E>,
    forward:Assignment, reverse:Assignment, cap:Assignment,
    lp:sg::Projection<V<P>>, rp:sg::Projection<V<P>>,
    lorder:sg::Orientation,rorder:sg::Orientation,
    left_window:empirical::Window,right_window:empirical::Window,
    left_journals:sg::JournalLink<Paired<P,S,GameLocal<G,M>,C,D,U,A>,LH,LK>,
    right_journals:sg::JournalLink<Paired<P,(F,I),GameLocal<J,M>,(K,T),D,U,A>,RH,RK>,
)
    requires weight(setup)>0, forward.covered_by(cap), reverse.covered_by(cap),
        cap.counts.len()==10, cap.nums.len()==59,
        ({
            let common=sampling::trials(base,obs,h,setup);
            let w=weight(common);
            let x=accepts(game::<P,G,M,U,A,D,B>(notify,learn,plan,finish),fixed_arm::<P,G,M,Z,D,U,A>(common,init_g));
            let y=accepts(game::<P,J,M,U,A,D,B>(notify,learn,plan,finish),fixed_arm::<P,J,M,Z,D,U,A>(common,init_j));
            &&& signed(guess(x,y,w),guess(y,x,w),w,issued_expression::reported(forward.counts,forward.nums),forward.den)
            &&& signed(guess(y,x,w),guess(x,y,w),w,issued_expression::reported(reverse.counts,reverse.nums),reverse.den)
        }),
    ensures ({
        let left=exterior::<P,G,E,M,Z,S,C,D,U,A>(source,base,init_g,obs,left_mask,h,setup);
        let right=exterior::<P,J,E,M,Z,(F,I),(K,T),D,U,A>(function,base,init_j,obs,right_mask,h,setup);
        let real_trials=sampling::trials(source,obs,h,setup);
        let ideal_trials=sampling::trials(function,obs,h,setup);
        let common=sampling::trials(base,obs,h,setup);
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
    four_marginals::<P,G,J,E,M,Z,S,F,I,C,K,T,D,U,A>(source,function,base,init_g,init_j,obs,left_mask,right_mask,h,setup);
    let left=exterior::<P,G,E,M,Z,S,C,D,U,A>(source,base,init_g,obs,left_mask,h,setup);
    let right=exterior::<P,J,E,M,Z,(F,I),(K,T),D,U,A>(function,base,init_j,obs,right_mask,h,setup);
    let real_trials=sampling::trials(source,obs,h,setup);
    let ideal_trials=sampling::trials(function,obs,h,setup);
    let common=sampling::trials(base,obs,h,setup);
    assert(weight(common)>0) by(nonlinear_arith)
        requires weight(setup)>0,weight(fair(h.bits()))>0,weight(common)==weight(setup)*weight(fair(h.bits()));
    crate::stopped_response_issued::stopped_issued_application_bound::<
        P,G,J,S,C,F,I,K,T,M,Z,U,A,D,B,Directive,Release,LC,LH,LK,RC,RH,RK>(
        notify,direct_observe,deployed,sim_observe,propose,functionality,publish,learn,plan,finish,
        left,right,real_trials,ideal_trials,common,init_g,init_j,forward,reverse,cap,
        lp,rp,lorder,rorder,left_window,right_window,left_journals,right_journals);
}
}
