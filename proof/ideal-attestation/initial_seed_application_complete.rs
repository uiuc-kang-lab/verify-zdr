// Specialization of #312 to two joint public-document and private-initial-seed laws.
pub mod initial_seed_complete {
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

use initial_application::{Source,Derived,Evidence,sufficient,represented,initial_words,remaining_capacity};
use trial_sampling::Horizon;
use unconditioned_packet::{least,State};
use unconditioned_runtime::Gate;

verus! {
pub proof fn complete<S,V,I,L,R,C,T,M,U,A,B,F,G,H,
    Machine:Gate<V,F,M=M,U=U,A=A,B=B>,P:PacketPort<State=G>,Q:PacketPort<State=H>,
    D:Source<V,F,P,Machine>,E:Source<V,F,Q,Machine,Script=D::Script,Format=D::Format>>(
    p:Prefix<S,V,I>,dev:Own<S,I,V>,reference:Own<S,I,V>,lo:Side<S,V,M,U,A,B,F,G>,hi:Side<S,V,M,U,A,B,F,H>,
    left:Plan<End<S,V>,L,State<M,G>,C,(u64,u64),F,U,A>,right:Plan<End<S,V>,R,State<M,H>,T,(u64,u64),F,U,A>,
    xs:Law<D::Entropy>,ys:Law<E::Entropy>,lw:Evidence<V,P>,rw:Evidence<V,Q>,lc:nat,rc:nat,f:Assignment,r:Assignment,cap:Assignment)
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
            let x=|x:D::Entropy|<Derived<D> as Draw<V,F,P,Machine>>::project(x).start;let y=|y:E::Entropy|<Derived<E> as Draw<V,F,Q,Machine>>::project(y).start;
            let w=p.total()*weight(fair(lo.h.bits()));let yes=lo.votes(p,xs,x,true)+hi.votes(p,ys,y,false);
            let no=lo.votes(p,xs,x,false)+hi.votes(p,ys,y,true);
            &&& lo.h.rounds<=usize::MAX && lo.h.bits_per_round<=usize::MAX && lo.h.bits()<=usize::MAX
            &&& initial_words(lw,lo.h.rounds) && initial_words(rw,hi.h.rounds)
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
    let cfg=Machine::config();let l=lw.view(cfg.e,cfg.c);let rview=rw.view(cfg.e,cfg.c);
    if weight(p.setup())>0{
        remaining_capacity(lw,cfg.e,cfg.c,lo.h.rounds);remaining_capacity(rw,cfg.e,cfg.c,hi.h.rounds);
        represented::<S,V,I,M,U,A,B,F,P,Machine,D>(lw,p,dev,lo,xs,lc);
        represented::<S,V,I,M,U,A,B,F,Q,Machine,E>(rw,p,reference,hi,ys,rc);
    }
    represented_setup_complete::complete::<S,V,I,L,R,C,T,M,U,A,B,F,G,H,Machine,P,Q,Derived<D>,Derived<E>>(
        p,dev,reference,lo,hi,left,right,xs,ys,l,rview,lc,rc,f,r,cap);
}
}
}
