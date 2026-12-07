pub mod wide_draw {
use super::*;
verus! {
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
pub proof fn application<L,M,U,A,B,F,G,S,R,C,T,V,J,I,Builder:packet_reduction::Builder<L,F,M=M,U=U,A=A,B=B>,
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
        let n=total_rank::space();let t=weight(base);let a=weight(l.source);let b=weight(r.source);
        let initial=cut((),full_rule,held);
        let lb=|a:issuer_trial_lift::Row<V,J>|physical_schedule::word(lp(a),owner);
        let rb=|a:issuer_trial_lift::Row<V,I>|physical_schedule::word(rp(a),owner);
        let x=ob::accepts(l.source,lb,full_rule,initial,check);let y=ob::accepts(r.source,rb,full_rule,initial,check);
        let el=schedule_loss::total(l.source,lb,|a|l.word(a),fill,full_rule,initial);let er=schedule_loss::total(r.source,rb,|a|r.word(a),fill,full_rule,initial);
        let rl=l.reference(left.arm.source,left.arm.observer,h,setup);let rr=r.reference(right.arm.source,right.arm.observer,h,setup);
        let dl=l.charge(rl,ml);let dr=r.charge(rr,mr);
        let m=left.limit(setup,h.rounds)+packet_instance::allowance(w,common)+right.limit(setup,h.rounds);
        let sim=total_rank::votes(program.table(),weight(base),bits,l.ex.rule,test);
        &&& x==physical_schedule::votes(l.source,lp,owner,full_rule,initial,check)
        &&& y==physical_schedule::votes(r.source,rp,owner,full_rule,initial,check)
        &&& w>0 && x<=a && y<=b && el<=a && er<=b
        &&& total_rank::side_bound(a,w,x,n,t,sim,dl,m,el) && total_rank::side_bound(b,w,y,n,t,sim,dr,m,er)
        &&& outcome(a,b,w,x,y,dl+w*el,dr+w*er,m)
    }),
{
    super::complete::<L,M,U,A,B,F,G,S,R,C,T,V,J,I,Builder,P0,P1>(
        l,r,lpre,rpre,d,left,right,g0,g1,ls,gs,h,forward,reverse,common,env,host,test,ml,mr,program,base,bits,
        prior,decide,held,fill,full_rule,check,owner,lp,rp);
    let setup=product(ls,gs);let w=packet_instance::mass(d,ls,gs,h);let initial=cut((),full_rule,held);
    let n=total_rank::space();let t=weight(base);let a=weight(l.source);let b=weight(r.source);
    let lb=|a:issuer_trial_lift::Row<V,J>|physical_schedule::word(lp(a),owner);
    let rb=|a:issuer_trial_lift::Row<V,I>|physical_schedule::word(rp(a),owner);
    let x=ob::accepts(l.source,lb,full_rule,initial,check);let y=ob::accepts(r.source,rb,full_rule,initial,check);
    let el=schedule_loss::total(l.source,lb,|a|l.word(a),fill,full_rule,initial);let er=schedule_loss::total(r.source,rb,|a|r.word(a),fill,full_rule,initial);
    let rl=l.reference(left.arm.source,left.arm.observer,h,setup);let rr=r.reference(right.arm.source,right.arm.observer,h,setup);
    let dl=l.charge(rl,ml);let dr=r.charge(rr,mr);
    let m=left.limit(setup,h.rounds)+packet_instance::allowance(w,common)+right.limit(setup,h.rounds);
    let sim=total_rank::votes(program.table(),weight(base),bits,l.ex.rule,test);
    packet_instance::application::<L,M,U,A,B,F,G,S,R,C,T,Builder,P0,P1>(
        d,left,right,g0,g1,ls,gs,h,forward,reverse,common);
    l.represented(left.arm.source,left.arm.observer,h,setup,left.arm.left,env,host,test);
    r.represented(right.arm.source,right.arm.observer,h,setup,right.arm.left,env,host,test);
    l.transfer(rl,test,ml);r.transfer(rr,test,mr);
    actual_votes(l,rl,test);actual_votes(r,rr,test);
    let lw=l.wordlaw(rl);let rw=r.wordlaw(rr);let rule=l.ex.rule;let t=weight(base);
    total_rank::calibrated(program.table(),base,lw,rw,rule,bits,test);
    on_rows(l,lb,fill,full_rule,initial,check);on_rows(r,rb,fill,full_rule,initial,check);
    let xl=l.votes(l.source,test);let yr=r.votes(r.source,test);
    let u=l.votes(rl,test);let v=r.votes(rr,test);
    assert(w*xl-a*u==xl*w-u*a) by(nonlinear_arith);
    assert(w*yr-b*v==yr*w-v*b) by(nonlinear_arith);
    total_rank::side(a,w,x,xl,u,v,n,t,sim,dl,m,el);
    assert(u+v==v+u);
    total_rank::side(b,w,y,yr,v,u,n,t,sim,dr,m,er);
}
}
}
