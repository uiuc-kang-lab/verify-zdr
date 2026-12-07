pub mod issuer_packet_instance {
use super::*;
use issuer_trial_lift::{Arm,Before,Method};
use issuer_packet_application::{after,outcome};
use trial_sampling::Horizon;
use application_prefix::TestCut;
use header_round::Visible;
use joint_bound::Plan;
use packet_reduction::{Reduction,Seed,product};
use packet_environment::PacketOracle;
use packet_math::Assignment;
use query_driver::Snapshot;
verus! {
/// The represented public projection cannot depend on another sealed key, unused
/// challenger words, or the fresh suffix draws when local setup is held fixed.
pub open spec fn public_projection<V,J>(row:issuer_trial_lift::Row<V,J>)->(issuance_coupling::Log,Seq<V>,bool){
    (row.issuer,row.prelude,row.live.is_some())
}
pub open spec fn independent<L,G,V,J,S,C,P,U,A,E>(a:Arm<(L,Seed<G>),V,J,S,C,P,U,A,E>)->bool{
    forall|local:L,g:Seed<G>,other:Seed<G>,t:Trial<S,C,P,U,A>,u:Trial<S,C,P,U,A>|
        #[trigger]public_projection(a.tag((local,g),t))==#[trigger]public_projection(a.tag((local,other),u))
}
pub proof fn local_projection<L,G,V,J,S,C,P,U,A,E>(a:Arm<(L,Seed<G>),V,J,S,C,P,U,A,E>,labels:spec_fn(L)->Before<V>)
    requires a.before==(|z:(L,Seed<G>)|labels(z.0)),
    ensures independent(a),
{}
/// The concrete #294 packet process receives its original local/challenger product,
/// seven-port resource assignments and one common signed allowance. Source population
/// weights can still differ from each other and from the middle denominator.
pub proof fn complete<L,M,U,A,B,F,G,S,R,C,T,V,E,J,I,Builder:packet_reduction::Builder<L,F,M=M,U=U,A=A,B=B>,
    P0:packet_environment::PacketPort<State=G>,P1:packet_environment::PacketPort<State=G>>(
    l:Arm<(L,Seed<G>),V,J,S,C,Visible<F>,U,A,E>,r:Arm<(L,Seed<G>),V,I,R,T,Visible<F>,U,A,E>,
    lpre:spec_fn(L)->Before<V>,rpre:spec_fn(L)->Before<V>,
    d:Reduction<L,M,U,A,B,F>,
    left:Plan<(L,Seed<G>),S,((M,Snapshot),Seed<G>),C,(u64,u64),F,U,A>,
    right:Plan<(L,Seed<G>),R,((M,Snapshot),Seed<G>),T,(u64,u64),F,U,A>,
    g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,ls:Law<L>,gs:Law<Seed<G>>,h:Horizon,
    forward:Assignment,reverse:Assignment,common:Assignment,
    env:Env<Visible<F>,U>,host:Host<Visible<F>,A>,test:TestCut<E>,ml:Method,mr:Method)
    requires d==Builder::config(),g0==P0::game(),g1==P1::game(),
        packet_instance::certified(d,g0,g1,ls,gs,h,forward,reverse,common),weight(product(ls,gs))>0,
        packet_instance::realizable::<L,F,G,Builder,P0,P1>(ls,gs,h),
        left.arm.width==h.bits_per_round,right.arm.width==h.bits_per_round,
        left.arm.observer==d.strategies(),right.arm.observer==d.strategies(),
        left.arm.game==d.sampler(),right.arm.game==d.sampler(),
        left.arm.right==packet_reduction::world(d.plan,d.publish,g0),right.arm.right==packet_reduction::world(d.plan,d.publish,g1),
        forall|k:nat|k<h.rounds ==> #[trigger]left.ready(product(ls,gs),k),
        forall|k:nat|k<h.rounds ==> #[trigger]right.ready(product(ls,gs),k),
        l.before==(|z:(L,Seed<G>)|lpre(z.0)),r.before==(|z:(L,Seed<G>)|rpre(z.0)),
        l.ex.rule==r.ex.rule,l.ex.pre==r.ex.pre,l.ex.feed==r.ex.feed,l.open==r.open,
        weight(l.source)>0,weight(r.source)>0,
        l.admitted(left.arm.source,left.arm.observer,h,product(ls,gs),left.arm.left,env,host,test),
        r.admitted(right.arm.source,right.arm.observer,h,product(ls,gs),right.arm.left,env,host,test),
        l.can_use(l.reference(left.arm.source,left.arm.observer,h,product(ls,gs)),ml),
        r.can_use(r.reference(right.arm.source,right.arm.observer,h,product(ls,gs)),mr),
    ensures ({
        let setup=product(ls,gs);let w=packet_instance::mass(d,ls,gs,h);let eps=packet_instance::allowance(w,common);
        let a=weight(l.source);let b=weight(r.source);let x=l.votes(l.source,test);let y=r.votes(r.source,test);
        let rl=l.reference(left.arm.source,left.arm.observer,h,setup);let rr=r.reference(right.arm.source,right.arm.observer,h,setup);
        let middle=left.limit(setup,h.rounds)+eps+right.limit(setup,h.rounds);
        &&& weight(rl)==w && weight(rr)==w && w>0 && w==(weight(ls)*weight(gs))*finite_oracle::power(2,h.bits())
        &&& independent(l) && independent(r)
        &&& outcome(a,b,w,x,y,l.charge(rl,ml),r.charge(rr,mr),middle)
    }),
{
    local_projection(l,lpre);local_projection(r,rpre);
    packet_instance::application::<L,M,U,A,B,F,G,S,R,C,T,Builder,P0,P1>(
        d,left,right,g0,g1,ls,gs,h,forward,reverse,common);
    packet_reduction::product_mass(ls,gs);
    let set=product(ls,gs);let w=packet_instance::mass(d,ls,gs,h);
    after(l,r,left,right,set,h,env,host,test,ml,mr,packet_instance::allowance(w,common));
}
}
}
