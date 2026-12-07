pub mod shared_application {
use super::*;
use issuer_trial_lift::{Arm,Before,Method};
use issuer_packet_application::outcome;
use trial_sampling::Horizon;
use application_prefix::TestCut;
use header_round::Visible;
use joint_bound::Plan;
use packet_reduction::{Reduction,Seed,product};
use packet_environment::PacketOracle;
use packet_math::Assignment;
use query_driver::Snapshot;
use application_prefix::Word;
use stopped_public_observer::{Cut,cut};
use common_driver::{mixture,returned,supported,WORDS};
use midpoint_distance::{close,side};
verus! {
// Translate each actual arm into the stopped vote on its emitted words. The
// issuer's inner helper for this equality is private to its own module.
proof fn actual_votes<Z,V,J,S,C,P,U,A>(
    arm:Arm<Z,V,J,S,C,P,U,A,u32>, rows:Law<issuer_trial_lift::Row<V,J>>, test:TestCut<u32>)
    ensures weight(arm.wordlaw(rows))==weight(rows), ({
        let f=|w:Word<u32>|test(cut((),arm.ex.rule,w));
        stopped_public_law::yes(arm.wordlaw(rows),f)==arm.votes(rows,test)
    }),
{
    let f=|w:Word<u32>|test(cut((),arm.ex.rule,w));
    let emit=|row:issuer_trial_lift::Row<V,J>|arm.word(row);
    issuer_trial_lift::same_units(rows,|_:issuer_trial_lift::Row<V,J>|0nat);
    issuer_trial_lift::same_units(arm.wordlaw(rows),confined_boundary::receipt_public_law::indicator(f));
    issuance_law::mapped(rows,emit,f);
    assert((|t:issuer_trial_lift::Row<V,J>|f(emit(t))) =~=
           (|t:issuer_trial_lift::Row<V,J>|test(arm.ex.final_cut(t).1)));
    assert(confined_boundary::receipt_public_law::indicator(f) =~=
           (|w:Word<u32>|if f(w){1nat}else{0nat}));
}
pub proof fn shared<L,M,U,A,B,F,G,S,R,C,T,V,J,I,Builder:packet_reduction::Builder<L,F,M=M,U=U,A=A,B=B>,
    P0:packet_environment::PacketPort<State=G>,P1:packet_environment::PacketPort<State=G>>(
    l:Arm<(L,Seed<G>),V,J,S,C,Visible<F>,U,A,u32>,r:Arm<(L,Seed<G>),V,I,R,T,Visible<F>,U,A,u32>,
    lpre:spec_fn(L)->Before<V>,rpre:spec_fn(L)->Before<V>,
    d:Reduction<L,M,U,A,B,F>,
    left:Plan<(L,Seed<G>),S,((M,Snapshot),Seed<G>),C,(u64,u64),F,U,A>,
    right:Plan<(L,Seed<G>),R,((M,Snapshot),Seed<G>),T,(u64,u64),F,U,A>,
    g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,ls:Law<L>,gs:Law<Seed<G>>,h:Horizon,
    forward:Assignment,reverse:Assignment,common:Assignment,
    env:Env<Visible<F>,U>,host:Host<Visible<F>,A>,test:TestCut<u32>,ml:Method,mr:Method,
    program:&common_driver::Driver,base:Law<application_prefix::Word<u32>>,bits:Seq<bool>,
    prior:Word<u32>,decide:spec_fn(Word<u32>,Option<Cut<u32>>)->bool)
    requires test==(|c:Cut<u32>|decide(prior,Some(c))),
        d==Builder::config(),g0==P0::game(),g1==P1::game(),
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
        ({let setup=product(ls,gs);
          let rl=l.reference(left.arm.source,left.arm.observer,h,setup);
          let rr=r.reference(right.arm.source,right.arm.observer,h,setup);
          &&& program.shape() && program.total==weight(base) && bits.len()<=u32::MAX
          &&& supported(program.table(),base,l.wordlaw(rl),r.wordlaw(rr),l.ex.rule,bits)}),
    ensures ({
        let setup=product(ls,gs);let w=packet_instance::mass(d,ls,gs,h);
        let n=WORDS as nat;let drop=n%weight(base);
        let a=weight(l.source);let b=weight(r.source);
        let x=l.votes(l.source,test);let y=r.votes(r.source,test);
        let rl=l.reference(left.arm.source,left.arm.observer,h,setup);
        let rr=r.reference(right.arm.source,right.arm.observer,h,setup);
        let dl=l.charge(rl,ml);let dr=r.charge(rr,mr);
        let m=left.limit(setup,h.rounds)+packet_instance::allowance(w,common)+right.limit(setup,h.rounds);
        let sim=returned(program.table(),program.total as nat,bits,l.ex.rule,test,decide(prior,None));
        &&& weight(rl)==w && weight(rr)==w && w>0
        &&& close(a,w,x,n,sim,drop,dl,m)
        &&& close(b,w,y,n,sim,drop,dr,m)
        &&& outcome(a,b,w,x,y,dl,dr,m)
    }),
{
    issuer_packet_instance::complete::<L,M,U,A,B,F,G,S,R,C,T,V,u32,J,I,Builder,P0,P1>(
        l,r,lpre,rpre,d,left,right,g0,g1,ls,gs,h,forward,reverse,common,env,host,test,ml,mr);
    packet_instance::application::<L,M,U,A,B,F,G,S,R,C,T,Builder,P0,P1>(
        d,left,right,g0,g1,ls,gs,h,forward,reverse,common);
    let table=program.table();let on_reject=decide(prior,None);
    let setup=product(ls,gs);let w=packet_instance::mass(d,ls,gs,h);
    let al=left.arm;let ar=right.arm;
    let rl=l.reference(al.source,al.observer,h,setup);let rr=r.reference(ar.source,ar.observer,h,setup);
    l.represented(al.source,al.observer,h,setup,al.left,env,host,test);
    r.represented(ar.source,ar.observer,h,setup,ar.left,env,host,test);
    l.transfer(rl,test,ml); r.transfer(rr,test,mr);
    actual_votes(l,rl,test); actual_votes(r,rr,test);
    let lw=l.wordlaw(rl);let rw=r.wordlaw(rr);let rule=l.ex.rule;
    let pass=|x:Word<u32>|test(cut((),rule,x));
    mixture(table,base,lw,rw,rule,bits,test,on_reject);
    let total=weight(base);let n=WORDS as nat;let z=stopped_public_law::yes(base,pass);
    let u=l.votes(rl,test);let v=r.votes(rr,test);
    let sim=returned(table,total,bits,rule,test,on_reject);
    let missing=if on_reject {1nat} else {0nat};
    let m=left.limit(setup,h.rounds)+packet_instance::allowance(w,common)+right.limit(setup,h.rounds);
    let pl=|row:issuer_trial_lift::Row<V,J>|test(l.ex.final_cut(row).1);
    let pr=|row:issuer_trial_lift::Row<V,I>|test(r.ex.final_cut(row).1);
    issuer_trial_lift::bounded_count(l.source,pl);issuer_trial_lift::bounded_count(r.source,pr);
    let x=l.votes(l.source,test);let y=r.votes(r.source,test);
    let a=weight(l.source);let b=weight(r.source);
    assert(w*x-a*u==x*w-u*a) by(nonlinear_arith);
    assert(w*y-b*v==y*w-v*b) by(nonlinear_arith);
    assert(-l.charge(rl,ml)<=w*x-a*u<=l.charge(rl,ml));
    assert(-r.charge(rr,mr)<=w*y-b*v<=r.charge(rr,mr));
    side(weight(l.source),w,l.votes(l.source,test),u,v,n,total,z,sim,missing,l.charge(rl,ml),m);
    assert(total*(u+v)==total*(v+u)) by(nonlinear_arith);
    side(weight(r.source),w,r.votes(r.source,test),v,u,n,total,z,sim,missing,r.charge(rr,mr),m);
}
}
}
