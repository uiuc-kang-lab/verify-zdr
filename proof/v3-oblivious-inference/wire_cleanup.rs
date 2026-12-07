//! Adaptive cleanup postprocessing and a first-discrepancy charge for physical teardown.
use super::*;
use super::{reconstruction as rec,seeded};
use vstd::prelude::*;
#[path="wire_cleanup_pmu.rs"]
pub mod counters;

verus! {
pub struct Output<G> {pub fragments:Seq<(G,Seq<u8>)>,pub ready:Option<bool>,pub receive:Option<bool>,pub retired:nat}
pub open spec fn emit<G>(x:Output<G>,before:nat)->Wire<G> {
    Wire{fragments:x.fragments,guest:((before+x.retired,x.ready,x.receive),None)}
}
pub type PublicStep<L,A,K,G>=spec_fn(L,A,K)->(L,Output<G>);
pub type NativeStep<R,U,A,K,G>=spec_fn(R,U,A,K)->(R,Output<G>,Option<nat>,Seq<j::PrivateReply>);
pub open spec fn public<L,U,A,K,G>(step:PublicStep<L,A,K,G>)->j::World<(L,nat),K,Wire<G>,U,A> {
    |s:(L,nat),_:U,a:A,k:K|{
        let (next,out)=step(s.0,a,k);
        ((next,s.1+out.retired),emit(out,s.1),seq![])
    }
}
pub open spec fn native<R,U,A,K,G>(step:NativeStep<R,U,A,K,G>)->j::World<(R,nat),K,Wire<G>,U,A> {
    |s:(R,nat),u:U,a:A,k:K|{
        let (next,out,stamp,private)=step(s.0,u,a,k);
        let visible=emit(out,s.1);
        ((next,s.1+out.retired),Wire{guest:(visible.guest.0,stamp),..visible},private)
    }
}
pub open spec fn closing<G>(h:j::HostHistory<Wire<G>>,opening:nat)->nat {
    if h.len()==0 {opening} else {h.last().1.guest.0.0}
}
pub proof fn row<L,U,A,K,G>(step:PublicStep<L,A,K,G>,s:(L,nat),u:U,a:A,k:K)
    ensures ({
        let r=public(step)(s,u,a,k);let out=step(s.0,a,k).1;
        &&& r.1.guest.0.0==s.1+out.retired && r.0.1==r.1.guest.0.0
        &&& r.1.fragments==out.fragments && r.1.guest.1.is_none() && r.2.len()==0
    }),
{}
pub proof fn retained<L,U,A,K,G>(step:PublicStep<L,A,K,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,
    s:(L,nat),h:j::History<Wire<G>>,tape:Seq<K>)
    ensures ({
        let end=j::run(public(step),env,host,s,h,tape);
        &&& h.is_prefix_of(end)
        &&& forall|i:int| h.len()<=i<end.len() ==> (#[trigger] end[i]).private.len()==0 &&
            end[i].public.guest.1.is_none() && end[i].public.guest.0.0>=s.1
    }),
    decreases tape.len(),
{
    let w=public(step);let end=j::run(w,env,host,s,h,tape);
    j::retains(w,env,host,s,h,tape);
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let (after,obs)=j::advance(w,host,s,h,cmd,tape[0]);
        let more=h.push(obs);retained(step,env,host,after,more,tape.skip(1));
        assert(more.is_prefix_of(end));
        assert forall|i:int| h.len()<=i<end.len() implies (#[trigger] end[i]).private.len()==0 &&
            end[i].public.guest.1.is_none() && end[i].public.guest.0.0>=s.1 by {
            if i==h.len() {assert(end[i]==more[i]);}
        }
    }
}
// Recover the surviving application state at its actual adaptive stop.
pub open spec fn finish<S,C,U,A,G>(w:j::World<S,C,Wire<G>,U,A>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,
    s:S,h:j::History<Wire<G>>,t:Seq<C>)->(S,j::History<Wire<G>>) decreases t.len() {
    if t.len()==0 || env(h).is_none() {(s,h)} else {
        let (next,obs)=j::advance(w,host,s,h,env(h).unwrap(),t[0]);finish(w,env,host,next,h.push(obs),t.skip(1))
    }
}
pub proof fn surviving<S,C,U,A,G>(w:j::World<S,C,rec::Released<G>,U,A>,inc:rec::Actual<S,U,A,C>,
    env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,s:(S,nat),h:j::History<Wire<G>>,t:Seq<C>,opening:nat)
    requires s.1==closing(j::host_history(h),opening),
    ensures ({
        let physical=rec::physical_world(w,inc);let end=finish(physical,env,host,s,h,t);
        &&& end.1==j::run(physical,env,host,s,h,t)
        &&& end.0.1==closing(j::host_history(end.1),opening)
    }),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let physical=rec::physical_world(w,inc);let (next,obs)=j::advance(physical,host,s,h,env(h).unwrap(),t[0]);
        let more=h.push(obs);assert(j::host_history(more).last()==(obs.signal,obs.public));
        surviving(w,inc,env,host,next,more,t.skip(1),opening);
    }
}
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
pub struct Controller<G,U,A> {
    pub app_env:j::Env<Wire<G>,U>,pub app_host:j::Host<Wire<G>,A>,
    pub env:j::Env<Wire<G>,U>,pub host:j::Host<Wire<G>,A>,pub test:j::Test<Wire<G>>,
}
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(G)]
pub struct Arm<S,C,R,K,U,A,G> {
    pub app:j::World<S,C,rec::Released<G>,U,A>,pub inc:rec::Actual<S,U,A,C>,pub law:prob::Law<(S,Seq<C>)>,
    pub carry:spec_fn(S)->R,pub cleanup:NativeStep<R,U,A,K,G>,
}
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(K)]
pub struct Common<L,A,K,G> {pub init:spec_fn(j::HostHistory<Wire<G>>)->L,pub step:PublicStep<L,A,K,G>}
pub open spec fn start<L,A,K,G>(p:Common<L,A,K,G>,h:j::History<Wire<G>>,opening:nat)->(L,nat) {
    let rows=j::host_history(h);((p.init)(rows),closing(rows,opening))
}
pub open spec fn pulled<L,U,A,K,G>(p:Common<L,A,K,G>,c:Controller<G,U,A>,opening:nat,tape:Seq<K>)->j::Test<Wire<G>> {
    |h:j::History<Wire<G>>|(c.test)(j::run(public(p.step),c.env,c.host,start(p,h,opening),h,tape))
}
// Each arm is run to its own application stop before the cleanup starts. The
// physical transition can inspect the surviving state and private request and
// can attempt to send new addressed data, any of which may cause a discrepancy.
pub enum Cause { Count, PublicOutput, AddressedReply }
pub struct Fault {pub round:nat,pub cause:Cause,pub actual_total:nat,pub predicted_total:nat}
pub open spec fn first_fault<R,L,U,A,K,G>(ph:NativeStep<R,U,A,K,G>,ps:PublicStep<L,A,K,G>,
    env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,r:(R,nat),l:(L,nat),
    h:j::History<Wire<G>>,t:Seq<K>)->Option<Fault> decreases t.len() {
    if t.len()==0 || env(h).is_none() {None} else {
        let cmd=env(h).unwrap();let x=j::advance(native(ph),host,r,h,cmd,t[0]);
        let y=j::advance(public(ps),host,l,h,cmd,t[0]);
        let actual=x.1.public.guest.0.0;let predicted=y.1.public.guest.0.0;
        if x.1.public!=y.1.public || x.1.private!=y.1.private {
            Some(Fault{round:0,actual_total:actual,predicted_total:predicted,
                cause:if actual!=predicted {Cause::Count} else if x.1.public!=y.1.public {Cause::PublicOutput}
                      else {Cause::AddressedReply}})
        } else {
            match first_fault(ph,ps,env,host,x.0,y.0,h.push(x.1),t.skip(1)) {
                None=>None,Some(f)=>Some(Fault{round:f.round+1,..f}),
            }
        }
    }
}
pub proof fn first_reached<R,L,U,A,K,G>(ph:NativeStep<R,U,A,K,G>,ps:PublicStep<L,A,K,G>,
    env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,r:(R,nat),l:(L,nat),
    h:j::History<Wire<G>>,t:Seq<K>)
    ensures ({
        let f=first_fault(ph,ps,env,host,r,l,h,t);
        let why=j::first(native(ph),public(ps),env,host,r,l,h,t,t);
        &&& f.is_none()==why.is_none()
        &&& f.is_some() ==> f.unwrap().round<t.len() &&
            ((f.unwrap().cause is Count)==(f.unwrap().actual_total!=f.unwrap().predicted_total)) &&
            ((f.unwrap().cause is AddressedReply)==(why==Some(j::Difference::Private)))
    }), decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let x=j::advance(native(ph),host,r,h,cmd,t[0]);
        let y=j::advance(public(ps),host,l,h,cmd,t[0]);
        if x.1.public==y.1.public && x.1.private==y.1.private {
            first_reached(ph,ps,env,host,x.0,y.0,h.push(x.1),t.skip(1));
        }
    }
}
// A secret-bearing resource may survive even after a first publicly identical
// cleanup round. Stopping there avoids a later discrepancy entirely.
pub open spec fn demo_output(n:nat)->Output<()> {Output{fragments:seq![],ready:None,receive:None,retired:n}}
pub open spec fn demo_native(private_reply:bool)->NativeStep<(bool,bool),(),(),(),()> {
    |r:(bool,bool),_,_,_|{
        let live=r.0 && r.1;
        ((r.0,true),demo_output(if live && !private_reply {2} else {1}),None,
            if live && private_reply {seq![j::PrivateReply{address:(0usize,0usize),reply:j::Reply::Closed}]} else {seq![]})
    }
}
pub open spec fn demo_sim()->PublicStep<(),(),(),()> {|_,_,_|((),demo_output(1))}
pub open spec fn stop(n:nat)->j::Env<Wire<()>,()> {
    |h:j::History<Wire<()>>|if h.len()<n {Some(((),Seq::<u8>::empty()))} else {None}
}
pub proof fn delayed_survivor(private_reply:bool)
    ensures ({
        let ph=demo_native(private_reply);let ps=demo_sim();let host:j::Host<Wire<()>,()>=|_,_|();
        let r=((true,false),0nat);let l=((),0nat);let tapes=seq![(),()];
        let short=first_fault(ph,ps,stop(1),host,r,l,seq![],tapes);
        let long=first_fault(ph,ps,stop(2),host,r,l,seq![],tapes);
        &&& short.is_none() && long.is_some() && long.unwrap().round==1
        &&& long.unwrap().cause==if private_reply {Cause::AddressedReply} else {Cause::Count}
    }),
{
    let ph=demo_native(private_reply);let ps=demo_sim();let host:j::Host<Wire<()>,()>=|_,_|();
    let e:j::History<Wire<()>>=seq![];let tapes=seq![(),()];let r=((true,false),0nat);let l=((),0nat);
    let cmd=((),Seq::<u8>::empty());
    let x=j::advance(native(ph),host,r,e,cmd,());let y=j::advance(public(ps),host,l,e,cmd,());
    assert(x.1==y.1);let after=e.push(x.1);let t=tapes.skip(1);
    assert(t =~= seq![()]);assert(t.first()==() && tapes.first()==());assert(after.len()==1);
    let a=j::advance(native(ph),host,x.0,after,cmd,());let b=j::advance(public(ps),host,y.0,after,cmd,());
    assert(private_reply ==> a.1.private.len()==1 && a.1.public==b.1.public && b.1.private.len()==0);
    assert(!private_reply ==> a.1.public.guest.0.0!=b.1.public.guest.0.0);
    let f=first_fault(ph,ps,stop(2),host,x.0,y.0,after,t);
    assert(f.is_some() && f.unwrap().round==0);
    assert(first_fault(ph,ps,stop(1),host,x.0,y.0,after,t).is_none());
    reveal_with_fuel(first_fault,2);
}
pub open spec fn trial<S,C,R,K,U,A,G,L,D>(a:Arm<S,C,R,K,U,A,G>,c:Controller<G,U,A>,p:Common<L,A,K,G>,
    step:Step<D,A,G>,l:Ledger<D>,z:(S,Seq<C>),tape:Seq<K>)->(nat,nat,nat) {
    let w=rec::physical_world(a.app,a.inc);
    let end=finish(w,c.app_env,c.app_host,(z.0,l.work),seq![],z.1);
    let h=end.1;let x=((a.carry)(end.0.0),end.0.1);let y=start(p,h,l.work);
    let physical=native(a.cleanup);
    let vote=(c.test)(j::run(physical,c.env,c.host,x,h,tape));
    let prediction=rec::score(a.app,a.inc,step,c.app_env,c.app_host,pulled(p,c,l.work,tape),l,z).0;
    (if vote {1} else {0},prediction,
        if first_fault(a.cleanup,p.step,c.env,c.host,x,y,h,tape).is_some() {1} else {0})
}
pub open spec fn scores<S,C,R,K,U,A,G,L,D>(a:Arm<S,C,R,K,U,A,G>,c:Controller<G,U,A>,p:Common<L,A,K,G>,
    step:Step<D,A,G>,l:Ledger<D>,tape:Seq<K>)->(nat,nat,nat) {
    let f=|z|trial(a,c,p,step,l,z,tape);
    (prob::expectation(a.law,|z|f(z).0),prob::expectation(a.law,|z|f(z).1),prob::expectation(a.law,|z|f(z).2))
}
pub proof fn loss<S,C,R,K,U,A,G,L,D>(a:Arm<S,C,R,K,U,A,G>,c:Controller<G,U,A>,p:Common<L,A,K,G>,
    step:Step<D,A,G>,l:Ledger<D>,tape:Seq<K>)
    ensures ({
        let v=scores(a,c,p,step,l,tape);
        let base=rec::totals(a.app,a.inc,step,c.app_env,c.app_host,pulled(p,c,l.work,tape),l,a.law);
        &&& v.1==base.0 && v.0<=v.1+v.2 && v.1<=v.0+v.2
    }),
{
    let f=|z|trial(a,c,p,step,l,z,tape);
    let w=rec::physical_world(a.app,a.inc);let physical=native(a.cleanup);let sim=public(p.step);
    let test=pulled(p,c,l.work,tape);
    assert forall|z:(S,Seq<C>)| ({
        let v=#[trigger] f(z);v.0<=v.1+v.2 && v.1<=v.0+v.2
    }) by {
        let end=finish(w,c.app_env,c.app_host,(z.0,l.work),seq![],z.1);
        let h=end.1;
        surviving(a.app,a.inc,c.app_env,c.app_host,(z.0,l.work),seq![],z.1,l.work);
        let x=((a.carry)(end.0.0),end.0.1);let y=start(p,h,l.work);
        first_reached(a.cleanup,p.step,c.env,c.host,x,y,h,tape);
        j::exact_first(physical,sim,c.env,c.host,x,y,h,tape,tape);
    }
    super::super::measured::sum(a.law,f);
    let r=|z|rec::score(a.app,a.inc,step,c.app_env,c.app_host,test,l,z);
    let g=|z:(S,Seq<C>)|f(z).1;let h=|z:(S,Seq<C>)|r(z).0;
    assert forall|z:(S,Seq<C>)| #[trigger] g(z)==h(z) by {}
    prob::agree(a.law,g,h);
}
pub open spec fn wire_ok<S,C,R,T,E,F,K,U,A,G,L,D>(a:Arm<S,C,R,K,U,A,G>,b:Arm<T,E,F,K,U,A,G>,
    c:Controller<G,U,A>,p:Common<L,A,K,G>,step:Step<D,A,G>,l:Ledger<D>,tape:Seq<K>,eps:nat)->bool {
    let test=pulled(p,c,l.work,tape);
    let x=rec::totals(a.app,a.inc,step,c.app_env,c.app_host,test,l,a.law);
    let y=rec::totals(b.app,b.inc,step,c.app_env,c.app_host,test,l,b.law);
    let m=prob::weight(a.law);let n=prob::weight(b.law);
    m>0 && n>0 && x.1*n<=y.1*m+eps && y.1*m<=x.1*n+eps
}
pub open spec fn price<S,C,R,T,E,F,K,U,A,G,L,D>(a:Arm<S,C,R,K,U,A,G>,b:Arm<T,E,F,K,U,A,G>,
    c:Controller<G,U,A>,p:Common<L,A,K,G>,step:Step<D,A,G>,l:Ledger<D>,tape:Seq<K>,eps:nat)->seeded::Votes {
    let test=pulled(p,c,l.work,tape);
    let x=rec::totals(a.app,a.inc,step,c.app_env,c.app_host,test,l,a.law);let y=rec::totals(b.app,b.inc,step,c.app_env,c.app_host,test,l,b.law);
    let f=scores(a,c,p,step,l,tape);let g=scores(b,c,p,step,l,tape);
    let m=prob::weight(a.law);let n=prob::weight(b.law);
    seeded::Votes{mass:m*n,real:f.0*n,ideal:g.0*m,wire:eps,real_bad:(x.2+f.2)*n,ideal_bad:(y.2+g.2)*m}
}
proof fn acc(x:nat,y:nat,b:nat,n:nat)
    requires x<=y+b,
    ensures x*n<=y*n+b*n,
{assert(x*n<=y*n+b*n) by(nonlinear_arith) requires x<=y+b;}
pub proof fn conditional<S,C,R,T,E,F,K,U,A,G,L,D>(a:Arm<S,C,R,K,U,A,G>,b:Arm<T,E,F,K,U,A,G>,
    c:Controller<G,U,A>,p:Common<L,A,K,G>,step:Step<D,A,G>,l:Ledger<D>,tape:Seq<K>,eps:nat)
    requires wire_ok(a,b,c,p,step,l,tape,eps),
    ensures seeded::bounded(price(a,b,c,p,step,l,tape,eps)),
{
    let test=pulled(p,c,l.work,tape);
    rec::compare(a.app,b.app,a.inc,b.inc,step,c.app_env,c.app_host,test,l,a.law,b.law,eps);
    loss(a,c,p,step,l,tape);loss(b,c,p,step,l,tape);
    let x=rec::totals(a.app,a.inc,step,c.app_env,c.app_host,test,l,a.law);let y=rec::totals(b.app,b.inc,step,c.app_env,c.app_host,test,l,b.law);
    let f=scores(a,c,p,step,l,tape);let g=scores(b,c,p,step,l,tape);
    let m=prob::weight(a.law);let n=prob::weight(b.law);
    acc(f.0,x.0,f.2,n);acc(x.0,f.0,f.2,n);acc(g.0,y.0,g.2,m);acc(y.0,g.0,g.2,m);
    assert((x.2+f.2)*n==x.2*n+f.2*n && (y.2+g.2)*m==y.2*m+g.2*m) by(nonlinear_arith);
}
// New cleanup coins have a common finite law independent of the application
// law. The two underlying application laws can use different states and coins.
pub proof fn postprocess<S,C,R,T,E,F,K,U,A,G,L,D>(a:Arm<S,C,R,K,U,A,G>,b:Arm<T,E,F,K,U,A,G>,
    c:Controller<G,U,A>,p:Common<L,A,K,G>,step:Step<D,A,G>,l:Ledger<D>,
    coins:prob::Law<Seq<K>>,eps:spec_fn(Seq<K>)->nat)
    requires prob::weight(coins)>0,
        forall|i:int| 0<=i<coins.len() ==> wire_ok(a,b,c,p,step,l,(#[trigger] coins[i]).0,eps(coins[i].0)),
    ensures ({
        let f=|t:Seq<K>|price(a,b,c,p,step,l,t,eps(t));let v=seeded::mixed(coins,f);
        &&& v.mass==prob::weight(coins)*(prob::weight(a.law)*prob::weight(b.law))
        &&& seeded::bounded(v)
        &&& v.wire+v.real_bad+v.ideal_bad==0 ==> v.real==v.ideal
    }),
{
    let f=|t:Seq<K>|price(a,b,c,p,step,l,t,eps(t));
    assert forall|i:int| 0<=i<coins.len() implies seeded::bounded(f((#[trigger] coins[i]).0)) by {
        let t=coins[i].0;conditional(a,b,c,p,step,l,t,eps(t));
    }
    seeded::integrate(coins,f);
    seeded::same_mass(coins,f,prob::weight(a.law)*prob::weight(b.law));
}
}
