pub mod reader_application {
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
use literal_observation::{self as ob,Full,Fill,State};
use common_driver::{returned,supported,WORDS};
verus! {
pub proof fn complete<L,M,U,A,B,F,G,S,R,C,T,V,J,I,Builder:packet_reduction::Builder<L,F,M=M,U=U,A=A,B=B>,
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
    prior:Word<u32>,decide:spec_fn(Word<u32>,Option<Cut<u32>>)->bool,
    held:Word<Full>,fill:Fill,full_rule:stopped_public_observer::Rule<(),Full>,check:spec_fn(State)->bool,
    owner:observer::Route,
    lp:spec_fn(issuer_trial_lift::Row<V,J>)->Seq<observer::Row>,rp:spec_fn(issuer_trial_lift::Row<V,I>)->Seq<observer::Row>)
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
        prior==ob::project(held),cut((),full_rule,held).seen==held,
        l.ex.rule==ob::coarse(fill,full_rule,cut((),full_rule,held)),
        test==ob::tester(fill,full_rule,cut((),full_rule,held),check),
        forall|i:int|0<=i<l.source.len() && (#[trigger]l.source[i]).1>0 ==> observer::valid(lp(l.source[i].0)),
        forall|i:int|0<=i<r.source.len() && (#[trigger]r.source[i]).1>0 ==> observer::valid(rp(r.source[i].0)),
    ensures ({
        let setup=product(ls,gs);let w=packet_instance::mass(d,ls,gs,h);
        let n=WORDS as nat;let drop=n%weight(base);let a=weight(l.source);let b=weight(r.source);
        let initial=cut((),full_rule,held);
        let lb=|a:issuer_trial_lift::Row<V,J>|physical_schedule::word(lp(a),owner);
        let rb=|a:issuer_trial_lift::Row<V,I>|physical_schedule::word(rp(a),owner);
        let x=ob::accepts(l.source,lb,full_rule,initial,check);let y=ob::accepts(r.source,rb,full_rule,initial,check);
        let el=schedule_loss::total(l.source,lb,|a|l.word(a),fill,full_rule,initial);let er=schedule_loss::total(r.source,rb,|a|r.word(a),fill,full_rule,initial);
        let rl=l.reference(left.arm.source,left.arm.observer,h,setup);let rr=r.reference(right.arm.source,right.arm.observer,h,setup);
        let dl=l.charge(rl,ml);let dr=r.charge(rr,mr);
        let m=left.limit(setup,h.rounds)+packet_instance::allowance(w,common)+right.limit(setup,h.rounds);
        let sim=returned(program.table(),program.total as nat,bits,l.ex.rule,test,decide(prior,None));
        &&& x==physical_schedule::votes(l.source,lp,owner,full_rule,initial,check)
        &&& y==physical_schedule::votes(r.source,rp,owner,full_rule,initial,check)
        &&& w>0 && x<=a && y<=b && el<=a && er<=b
        &&& literal_cost::close(a,w,x,n,sim,drop,dl,m,el) && literal_cost::close(b,w,y,n,sim,drop,dr,m,er)
        &&& outcome(a,b,w,x,y,dl+w*el,dr+w*er,m)
    }),
{
    shared_application::shared::<L,M,U,A,B,F,G,S,R,C,T,V,J,I,Builder,P0,P1>(
        l,r,lpre,rpre,d,left,right,g0,g1,ls,gs,h,forward,reverse,common,env,host,test,ml,mr,program,base,bits,prior,decide);
    let setup=product(ls,gs);let w=packet_instance::mass(d,ls,gs,h);let initial=cut((),full_rule,held);
    let n=WORDS as nat;let drop=n%weight(base);let a=weight(l.source);let b=weight(r.source);
    let lb=|a:issuer_trial_lift::Row<V,J>|physical_schedule::word(lp(a),owner);
    let rb=|a:issuer_trial_lift::Row<V,I>|physical_schedule::word(rp(a),owner);
    let x=ob::accepts(l.source,lb,full_rule,initial,check);let y=ob::accepts(r.source,rb,full_rule,initial,check);
    let el=schedule_loss::total(l.source,lb,|a|l.word(a),fill,full_rule,initial);let er=schedule_loss::total(r.source,rb,|a|r.word(a),fill,full_rule,initial);
    let rl=l.reference(left.arm.source,left.arm.observer,h,setup);let rr=r.reference(right.arm.source,right.arm.observer,h,setup);
    let dl=l.charge(rl,ml);let dr=r.charge(rr,mr);
    let m=left.limit(setup,h.rounds)+packet_instance::allowance(w,common)+right.limit(setup,h.rounds);
    let sim=returned(program.table(),program.total as nat,bits,l.ex.rule,test,decide(prior,None));
    physical_schedule::realized(l.source,lp,owner,full_rule,initial,check);
    physical_schedule::realized(r.source,rp,owner,full_rule,initial,check);
    on_rows(l,lb,fill,full_rule,initial,check);on_rows(r,rb,fill,full_rule,initial,check);
    let u=l.votes(l.source,test);let v=r.votes(r.source,test);
    literal_cost::side(a,w,x,u,n,sim,drop,dl,m,el);literal_cost::side(b,w,y,v,n,sim,drop,dr,m,er);
    two(a,b,w,x,y,u,v,el,er,dl,dr,m);
}
proof fn on_rows<Z,V,J,S,C,P,U,A>(arm:Arm<Z,V,J,S,C,P,U,A,u32>,full:spec_fn(issuer_trial_lift::Row<V,J>)->Word<Full>,
    fill:Fill,r:stopped_public_observer::Rule<(),Full>,prior:Cut<Full>,check:spec_fn(State)->bool)
    requires arm.ex.rule==ob::coarse(fill,r,prior),
    ensures ({let x=ob::accepts(arm.source,full,r,prior,check);let e=schedule_loss::total(arm.source,full,|a|arm.word(a),fill,r,prior);
        let u=arm.votes(arm.source,ob::tester(fill,r,prior,check));
        x<=weight(arm.source) && e<=weight(arm.source) && x<=u+e && u<=x+e}),
{
    let rows=arm.source;let test=ob::tester(fill,r,prior,check);let c=|z:issuer_trial_lift::Row<V,J>|arm.word(z);
    let f=|z:Word<u32>|test(cut((),arm.ex.rule,z));
    schedule_loss::counted(rows,full,c,fill,r,prior,check);
    let pre=|z:issuer_trial_lift::Row<V,J>|f(c(z));issuer_trial_lift::same_units(rows,|_:issuer_trial_lift::Row<V,J>|0nat);
    issuer_trial_lift::same_units(rows,confined_boundary::receipt_public_law::indicator(pre));
    assert(pre =~= (|z:issuer_trial_lift::Row<V,J>|test(arm.ex.final_cut(z).1)));
    assert(pre =~= (|z:issuer_trial_lift::Row<V,J>|test(cut((),ob::coarse(fill,r,prior),c(z)))));
    assert(confined_boundary::receipt_public_law::indicator(pre) =~= (|z:issuer_trial_lift::Row<V,J>|if pre(z){1nat}else{0nat}));
}
proof fn two(a:nat,b:nat,w:nat,x:nat,y:nat,u:nat,v:nat,el:nat,er:nat,dl:int,dr:int,m:nat)
    requires outcome(a,b,w,u,v,dl,dr,m),x<=a,y<=b,x<=u+el,u<=x+el,y<=v+er,v<=y+er,
    ensures outcome(a,b,w,x,y,dl+w*el,dr+w*er,m),
{
    let g=w*((u*b) as int-v*a);let d=w*((x*b) as int-y*a);let extra=b*(w*el)+a*(w*er);
    let q=x as int-u;let t=y as int-v;
    assert(d==g+w*b*q-w*a*t) by(nonlinear_arith)
        requires q==x as int-u,t==y as int-v,g==w*((u*b) as int-v*a),d==w*((x*b) as int-y*a);
    assert(-extra<=w*b*q-w*a*t<=extra) by(nonlinear_arith)
        requires -(el as int)<=q<=el,-(er as int)<=t<=er,extra==b*(w*el)+a*(w*er);
    let old=b*dl+(a*b)*m+a*dr;let cost=b*(dl+w*el)+(a*b)*m+a*(dr+w*er);
    assert(cost==old+extra) by(nonlinear_arith) requires cost==b*(dl+w*el)+(a*b)*m+a*(dr+w*er),
        old==b*dl+(a*b)*m+a*dr,extra==b*(w*el)+a*(w*er);
    assert(w*(x*b+(b-y)*a)==(a*b)*w+d && w*((a-x)*b+y*a)==(a*b)*w-d) by(nonlinear_arith)
        requires d==w*((x*b) as int-y*a),x<=a,y<=b;
}
}
}
