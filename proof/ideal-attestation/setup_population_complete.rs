// Full application transfer from two causal acquisition witnesses.
pub mod setup_population_complete {
use super::*;
use causal_coin_tree::{fair,fair_support};
use device_prefix::{Own,projects,normalized};
use device_prefix::endpoints::{End,Prefix};
use joint_bound::Plan;
use measured_application::{experiment,accept};
use packet_environment::PacketPort;
use packet_math::{Assignment,signed,epsilon};
use checked_packet_expression::reported;
use confined_boundary::receipt_channel_hybrid::guess;
use reached_application::{Side,transfer,within};
use sequential_budget::envelope;
use sequential_driver::Draw;
use setup_population_application::{Witness,sufficient,transfer_arm};
use trial_sampling::Horizon;
use unconditioned_packet::{least,State};
use unconditioned_runtime::Gate;

verus! {
pub proof fn complete<S,V,I,L,R,C,T,M,U,A,B,F,G,H,
    Machine:Gate<V,F,M=M,U=U,A=A,B=B>,P:PacketPort<State=G>,Q:PacketPort<State=H>,
    D:Draw<V,F,P,Machine>,E:Draw<V,F,Q,Machine,Script=D::Script,Format=D::Format>>(
    p:Prefix<S,V,I>,dev:Own<S,I,V>,reference:Own<S,I,V>,lo:Side<S,V,M,U,A,B,F,G>,hi:Side<S,V,M,U,A,B,F,H>,
    left:Plan<End<S,V>,L,State<M,G>,C,(u64,u64),F,U,A>,right:Plan<End<S,V>,R,State<M,H>,T,(u64,u64),F,U,A>,
    xs:Law<D::Entropy>,ys:Law<E::Entropy>,lw:Witness<S,V,P>,rw:Witness<S,V,Q>,lc:nat,rc:nat,f:Assignment,r:Assignment,cap:Assignment)
    requires D::policy()==E::policy(),D::limit()==E::limit(),
        normalized(p.kernel,p.width),projects(p.kernel,dev,true),projects(p.kernel,reference,false),
        lo.cfg==Machine::config(),hi.cfg==Machine::config(),lo.port==P::game(),hi.port==Q::game(),lo.h==hi.h,
        lo.view==hi.view,lo.tied(),hi.tied(),p.handoff==(|h:Seq<V>|Machine::handoff(h)),lo.stopped()==(|h:Seq<V>|Machine::stopped(h)),
        left.arm.observer==lo.view.bind() && right.arm.observer==lo.view.bind(),
        left.arm.width==lo.h.bits_per_round && right.arm.width==lo.h.bits_per_round,
        left.arm.game==lo.sampler() && right.arm.game==hi.sampler(),left.arm.right==lo.world() && right.arm.right==hi.world(),
        forall|k:nat|weight(p.setup())>0 && k<lo.h.rounds ==> #[trigger]left.ready(p.setup(),k),
        forall|k:nat|weight(p.setup())>0 && k<lo.h.rounds ==> #[trigger]right.ready(p.setup(),k),
        weight(p.setup())>0 ==> ({
            let x=|x:D::Entropy|D::project(x).start;let y=|y:E::Entropy|E::project(y).start;
            let w=p.total()*weight(fair(lo.h.bits()));let yes=lo.votes(p,xs,x,true)+hi.votes(p,ys,y,false);
            let no=lo.votes(p,xs,x,false)+hi.votes(p,ys,y,true);
            &&& lo.h.rounds<=usize::MAX && lo.h.bits_per_round<=usize::MAX && lo.h.bits()<=usize::MAX
            &&& forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 && (p.handoff)(x(xs[i].0).0) ==> x(xs[i].0).2.words.len()>=lo.h.rounds
            &&& forall|i:int|0<=i<ys.len() && (#[trigger]ys[i]).1>0 && (p.handoff)(y(ys[i].0).0) ==> y(ys[i].0).2.words.len()>=lo.h.rounds
            &&& sufficient::<S,V,I,M,U,A,B,F,P,Machine,D>(lw,p,dev,lo,xs,lc)
            &&& sufficient::<S,V,I,M,U,A,B,F,Q,Machine,E>(rw,p,reference,hi,ys,rc)
            &&& envelope(lo.cfg,lo.h,D::limit() as nat,f) && envelope(lo.cfg,lo.h,D::limit() as nat,r)
            &&& w>0 && cap.counts.len()==10 && cap.nums.len()==38 && f.covered_by(cap) && r.covered_by(cap)
            &&& signed(yes,no,w,reported(f.counts,f.nums),f.den) && signed(no,yes,w,reported(r.counts,r.nums),r.den)
        }),
    ensures ({
        let q=finite_oracle::power(2,lo.h.bits());let w=p.total()*q;
        let live=experiment(p,dev,left.arm.left,left.arm.source,lo.view,lo.h);
        let ideal=experiment(p,reference,right.arm.left,right.arm.source,lo.view,lo.h);
        let a=accept(lo.view,live);let b=accept(lo.view,ideal);
        let global=if weight(p.setup())==0{0nat}else{epsilon(w,reported(cap.counts,cap.nums),cap.den)+lc+rc};
        let cost=transfer(p.total(),weight(p.setup()),p.bad(),q,global,left.limit(p.setup(),lo.h.rounds)+right.limit(p.setup(),lo.h.rounds));
        &&& weight(live)==w && weight(ideal)==w && a<=w && b<=w
        &&& a<=b+cost && b<=a+cost && guess(a,b,w)<=w+cost && guess(b,a,w)<=w+cost
    }),
{
    fair_support(lo.h.bits());let q=weight(fair(lo.h.bits()));let w=p.total()*q;let zs=p.setup();let m=weight(zs);
    measured_application::observation(p,dev,true,left.arm.left,left.arm.source,lo.view,lo.h);
    measured_application::source(p,dev,true,left.arm.left,left.arm.source,lo.view,lo.h);
    measured_application::observation(p,reference,false,right.arm.left,right.arm.source,lo.view,lo.h);
    measured_application::source(p,reference,false,right.arm.left,right.arm.source,lo.view,lo.h);
    assert(q*p.bad()==p.bad()*q) by(nonlinear_arith);
    if m>0{
        let x=|x:D::Entropy|D::project(x).start;let y=|y:E::Entropy|E::project(y).start;
        transfer_arm::<S,V,I,M,U,A,B,F,P,Machine,D>(lw,p,dev,true,lo,xs,lc);
        transfer_arm::<S,V,I,M,U,A,B,F,Q,Machine,E>(rw,p,reference,false,hi,ys,rc);
        let a=lo.full(p,dev);let b=hi.full(p,reference);
        let left_vote=lo.votes(p,xs,x,false);let right_vote=hi.votes(p,ys,y,false);
        assert(lo.votes(p,xs,x,true)+right_vote==guess(left_vote,right_vote,w));
        assert(left_vote+hi.votes(p,ys,y,true)==guess(right_vote,left_vote,w));
        checked_packet_expression::bound(f,r,cap,left_vote,right_vote,w);
        measured_application::observation(p,dev,true,lo.world(),lo.sampler(),lo.view,lo.h);
        measured_application::observation(p,reference,false,hi.world(),hi.sampler(),lo.view,lo.h);
        measured_application::source(p,dev,true,lo.world(),lo.sampler(),lo.view,lo.h);
        measured_application::source(p,reference,false,hi.world(),hi.sampler(),lo.view,lo.h);
        let stop=measured_application::closed_mass(p,lo.view,lo.h);
        assert(lo.matched(p)+stop<=a && a<=lo.matched(p)+stop+q*p.bad());
        assert(hi.matched(p)+stop<=b && b<=hi.matched(p)+stop+q*p.bad());
        let global=epsilon(w,reported(cap.counts,cap.nums),cap.den)+lc+rc;
        assert(a<=b+global && b<=a+global);
        let mid=least(m*q,global+q*p.bad());
        assert(lo.matched(p)<=hi.matched(p)+mid && hi.matched(p)<=lo.matched(p)+mid);
        within(left,zs,lo.h);within(right,zs,lo.h);
    }else{assert(m*q==0);}
}
}
}
