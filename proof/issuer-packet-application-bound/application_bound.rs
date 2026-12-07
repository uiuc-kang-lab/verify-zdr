pub mod issuer_packet_application {
use super::*;
use issuer_trial_lift::{Arm,Method,Row};
use trial_sampling::{trials,Horizon};
use application_prefix::TestCut;
use header_round::Visible;
use joint_bound::Plan;
use confined_boundary::receipt_channel_hybrid::guess;
verus! {
/// All ticket counts have their original units. The observer still chooses a single Boolean test.
pub open spec fn outcome(a:nat,b:nat,w:nat,x:nat,y:nat,dl:int,dr:int,middle:nat)->bool{
    let cost=b*dl+(a*b)*middle+a*dr;
    let null=(a*b)*w;
    &&& x<=a && y<=b && 0<=dl && 0<=dr
    &&& -cost<=w*((x*b) as int-y*a)<=cost
    &&& w*(x*b+(b-y)*a)<=null+cost
    &&& w*((a-x)*b+y*a)<=null+cost
}
proof fn combine(a:nat,b:nat,w:nat,x:nat,y:nat,u:nat,v:nat,dl:int,dr:int,middle:nat)
    requires x<=a,y<=b,0<=dl,0<=dr,
        -dl<=x*w-u*a<=dl,-dr<=y*w-v*b<=dr,
        u<=v+middle,v<=u+middle,
    ensures outcome(a,b,w,x,y,dl,dr,middle),
{
    let left=(x*w) as int-u*a;let right=(y*w) as int-v*b;let gap=u as int-v;let net=(x*b) as int-y*a;
    assert(-(b*dl)<=b*left<=b*dl) by(nonlinear_arith) requires -dl<=left<=dl;
    assert(-(a*dr)<=a*right<=a*dr) by(nonlinear_arith) requires -dr<=right<=dr;
    let ab=a*b;
    assert(-(ab*middle)<=ab*gap<=ab*middle) by(nonlinear_arith) requires -middle<=gap<=middle;
    assert(w*net==b*left+ab*gap-a*right) by(nonlinear_arith)
        requires net==(x*b) as int-y*a,left==(x*w) as int-u*a,right==(y*w) as int-v*b,gap==u as int-v,ab==a*b;
    let cap=b*dl+ab*middle+a*dr;
    assert(-cap<=w*net<=cap);
    assert(w*(x*b+(b-y)*a)==ab*w+w*net && w*((a-x)*b+y*a)==ab*w-w*net) by(nonlinear_arith)
        requires net==(x*b) as int-y*a,ab==a*b;
}
// Separate the algebra so that both the abstract signed pair and the concrete original
// packet reduction can supply their independently proved middle comparison.
pub proof fn after<Z,V,J,I,S,C,R,T,F,U,A,E,M,G,D,K>(
    l:Arm<Z,V,J,S,C,Visible<F>,U,A,E>,r:Arm<Z,V,I,R,T,Visible<F>,U,A,E>,
    left:Plan<Z,S,(M,G),C,(D,K),F,U,A>,right:Plan<Z,R,(M,G),T,(D,K),F,U,A>,
    setup:Law<Z>,h:Horizon,env:Env<Visible<F>,U>,host:Host<Visible<F>,A>,test:TestCut<E>,ml:Method,mr:Method,eps:nat)
    requires
        l.ex.rule==r.ex.rule,l.ex.pre==r.ex.pre,l.ex.feed==r.ex.feed,l.open==r.open,
        weight(l.source)>0,weight(r.source)>0,
        l.admitted(left.arm.source,left.arm.observer,h,setup,left.arm.left,env,host,test),
        r.admitted(right.arm.source,right.arm.observer,h,setup,right.arm.left,env,host,test),
        l.can_use(l.reference(left.arm.source,left.arm.observer,h,setup),ml),
        r.can_use(r.reference(right.arm.source,right.arm.observer,h,setup),mr),
        ({let a=left.arm;let b=right.arm;let ls=trials(a.source,a.observer,h,setup);let rs=trials(b.source,b.observer,h,setup);
            let x=shared_bit::accepts(a.left,ls);let y=shared_bit::accepts(b.left,rs);let w=weight(ls);
            let m=left.limit(setup,h.rounds)+eps+right.limit(setup,h.rounds);
            &&& w>0 && w==weight(rs) && w==weight(setup)*finite_oracle::power(2,h.bits())
            &&& x<=y+m && y<=x+m}),
    ensures ({
        let a=weight(l.source);let b=weight(r.source);let x=l.votes(l.source,test);let y=r.votes(r.source,test);
        let w=weight(setup)*finite_oracle::power(2,h.bits());
        let rl=l.reference(left.arm.source,left.arm.observer,h,setup);let rr=r.reference(right.arm.source,right.arm.observer,h,setup);
        let middle=left.limit(setup,h.rounds)+eps+right.limit(setup,h.rounds);
        let dl=l.charge(rl,ml);let dr=r.charge(rr,mr);
        &&& weight(rl)==w && weight(rr)==w && w>0
        &&& outcome(a,b,w,x,y,dl,dr,middle)
    }),
{
    let a=left.arm;let b=right.arm;
    let rl=l.reference(a.source,a.observer,h,setup);let rr=r.reference(b.source,b.observer,h,setup);
    l.represented(a.source,a.observer,h,setup,a.left,env,host,test);r.represented(b.source,b.observer,h,setup,b.left,env,host,test);
    l.transfer(rl,test,ml);r.transfer(rr,test,mr);
    let pl=|t:Row<V,J>|test(l.ex.final_cut(t).1);let pr=|t:Row<V,I>|test(r.ex.final_cut(t).1);
    issuer_trial_lift::bounded_count(l.source,pl);issuer_trial_lift::bounded_count(r.source,pr);
    combine(weight(l.source),weight(r.source),weight(rl),l.votes(l.source,test),r.votes(r.source,test),
        l.votes(rl,test),r.votes(rr,test),l.charge(rl,ml),r.charge(rr,mr),left.limit(setup,h.rounds)+eps+right.limit(setup,h.rounds));
}
pub proof fn complete<Z,V,J,I,S,C,R,T,F,U,A,E,M,G,D,K,B,Q,O>(
    l:Arm<Z,V,J,S,C,Visible<F>,U,A,E>,r:Arm<Z,V,I,R,T,Visible<F>,U,A,E>,
    left:Plan<Z,S,(M,G),C,(D,K),F,U,A>,right:Plan<Z,R,(M,G),T,(D,K),F,U,A>,
    prepare:shared_bit::Prepare<M,U,A,D,B,Q>,finish:shared_bit::Finish<B,O,M,Visible<F>>,
    real_oracle:shared_bit::Oracle<G,Q,K,O>,dummy_oracle:shared_bit::Oracle<G,Q,K,O>,
    setup:Law<Z>,h:Horizon,env:Env<Visible<F>,U>,host:Host<Visible<F>,A>,test:TestCut<E>,ml:Method,mr:Method,eps:nat)
    requires weight(setup)>0,
        left.arm.width==h.bits_per_round,right.arm.width==h.bits_per_round,left.arm.observer==right.arm.observer,left.arm.game==right.arm.game,
        left.arm.right==shared_bit::driver(prepare,finish,real_oracle),right.arm.right==shared_bit::driver(prepare,finish,dummy_oracle),
        forall|k:nat| k<h.rounds ==> #[trigger]left.ready(setup,k),
        forall|k:nat| k<h.rounds ==> #[trigger]right.ready(setup,k),
        ({
            let a=left.arm;let common=trials(a.game,a.observer,Horizon{rounds:h.rounds,bits_per_round:a.width},setup);
            let x=shared_bit::accepts(a.right,common);let y=shared_bit::accepts(right.arm.right,common);let w=weight(common);
            &&& guess(x,y,w)<=guess(y,x,w)+2*eps && guess(y,x,w)<=guess(x,y,w)+2*eps
        }),

        l.ex.rule==r.ex.rule,l.ex.pre==r.ex.pre,l.ex.feed==r.ex.feed,l.open==r.open,
        weight(l.source)>0,weight(r.source)>0,
        l.admitted(left.arm.source,left.arm.observer,h,setup,left.arm.left,env,host,test),
        r.admitted(right.arm.source,right.arm.observer,h,setup,right.arm.left,env,host,test),
        l.can_use(l.reference(left.arm.source,left.arm.observer,h,setup),ml),
        r.can_use(r.reference(right.arm.source,right.arm.observer,h,setup),mr),
    ensures ({
        let a=weight(l.source);let b=weight(r.source);let x=l.votes(l.source,test);let y=r.votes(r.source,test);
        let w=weight(setup)*finite_oracle::power(2,h.bits());
        let rl=l.reference(left.arm.source,left.arm.observer,h,setup);let rr=r.reference(right.arm.source,right.arm.observer,h,setup);
        let middle=left.limit(setup,h.rounds)+eps+right.limit(setup,h.rounds);
        let dl=l.charge(rl,ml);let dr=r.charge(rr,mr);
        &&& weight(rl)==w && weight(rr)==w && w>0
        &&& outcome(a,b,w,x,y,dl,dr,middle)
    }),
{
    joint_bound::application(left,right,prepare,finish,real_oracle,dummy_oracle,setup,h.rounds,eps);
    assert(h==Horizon{rounds:h.rounds,bits_per_round:left.arm.width});
    after(l,r,left,right,setup,h,env,host,test,ml,mr,eps);
}
}
}
