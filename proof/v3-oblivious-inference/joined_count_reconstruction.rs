//! Reconstruct the host's application-visible counter from adjacent joined observations.
use super::*;
use crate::host_counter_partition::{joined as cut,stopped as stop,sweeps};
use stop::Observation;
use vstd::prelude::*;
#[path="joined_residual_budget.rs"] pub mod outside;

verus! {
pub struct Window {pub before:Observation,pub after:Observation,pub span:sweeps::Capture,
    pub task_prices:Option<Seq<Option<nat>>>,pub grant:Option<outside::Grant>}
// Two cumulative native prefixes and one interval counter cover the same
// physical execution and task domains. They may have different sample widths.
pub open spec fn aligned(w:Window)->bool {
    let a=w.before.capture;let b=w.after.capture;let c=w.span;
    &&& stop::projected(w.before) && stop::projected(w.after) && stop::extends(w.before,w.after)
    &&& c.runs==a.runs && c.d==a.d && c.h==a.h
    &&& match w.grant {
        None=>sweeps::valid(c),
        Some(_)=>scope::separated(c.d) && scope::resolved(c.d,c.h,c.runs.subrange(c.begin,c.end)),
    }
    &&& c.begin==a.end && c.end==b.end
}
proof fn append(id:nat,inv:ep::Invocation,pre:Seq<Run>,r:Seq<Run>)
    ensures pmu::domain(id,pre+r)==pmu::domain(id,pre)+pmu::domain(id,r),
        cut::remaining(id,inv,pre+r)==cut::remaining(id,inv,pre)+cut::remaining(id,inv,r),
    decreases r.len(),
{
    if r.len()==0 {assert(pre+r =~= pre);} else {
        append(id,inv,pre,r.drop_last());
        assert((pre+r).drop_last() =~= pre+r.drop_last());assert((pre+r).last()==r.last());
    }
}
pub struct Price {pub generator:nat,pub other_service:nat,pub recipient:nat,pub host:nat}
pub open spec fn sum(p:Price)->nat {p.generator+p.other_service+p.recipient+p.host}
// Some(n) enrolls an independently priced task on this interval. For None,
// both sweeps must determine that task's count. The vector follows the
// verified enrollment order, and includes every covered task exactly once.
pub open spec fn task_prices(c:sweeps::Capture,ts:Seq<ep::Task>,ns:Seq<Option<nat>>)->Option<nat>
    decreases ts.len(),
{
    if ts.len()!=ns.len() {None} else if ts.len()==0 {Some(0)} else {
        let prev=task_prices(c,ts.drop_last(),ns.drop_last());let t=ts.last();
        let d=sweeps::delta((c.open)(t),(c.close)(t));
        let r=c.runs.subrange(c.begin,c.end);
        match (prev,ns.last()) {
            (Some(p),Some(n)) if pmu::task(t,r)==n => Some(p+n),
            (Some(p),None) if d.low==d.high => Some(p+d.low),
            _=>None,
        }
    }
}
proof fn host_sum(c:sweeps::Capture,ts:Seq<ep::Task>,ns:Seq<Option<nat>>)
    requires sweeps::valid(c),task_prices(c,ts,ns).is_some(),
        sweeps::faithful(ts,c.runs,c.begin,c.end,c.open,c.close),
    ensures task_prices(c,ts,ns)==Some(pmu::host_work(ts,c.runs.subrange(c.begin,c.end))),
    decreases ts.len(),
{
    if ts.len()>0 {
        let pre=ts.drop_last();let t=ts.last();let one=seq![t];
        assert forall|i:int| 0<=i<pre.len() implies (#[trigger] pre[i])==ts[i] by {}
        host_sum(c,pre,ns.drop_last());
        assert(t==ts[ts.len()-1]);
        assert(sweeps::faithful(one,c.runs,c.begin,c.end,c.open,c.close));
        sweeps::interval(one,c.runs,c.begin,c.end,c.open,c.close);
        reveal_with_fuel(sweeps::sum,2);reveal_with_fuel(pmu::host_work,2);
    }
}
pub open spec fn prices(w:Window,p:Price)->bool {
    let c=w.span;let r=c.runs.subrange(c.begin,c.end);let h=sweeps::host_bounds(c);
    &&& stop::generator(w.before)+p.generator==stop::generator(w.after)
    &&& match w.grant {
        Some(g)=>outside::accepted(c,w.before.invocation,g)
            && p.other_service+p.recipient+p.host==outside::price(g),
        None=>{
            &&& p.other_service==cut::remaining(c.d.service,w.before.invocation,r)
            &&& p.recipient==pmu::domain(c.d.recipient,r)
            &&& match w.task_prices {
                None=>h.low==p.host && h.high==p.host,
                Some(ns)=>task_prices(c,pmu::keys(c.terminal),ns)==Some(p.host),
            }
        },
    }
}
// Prove the increment using interval PMUs directly. Subtracting independent
// cumulative PMU upper/lower bounds can lose an otherwise exact host price.
pub proof fn increment(w:Window,p:Price)
    requires aligned(w),prices(w,p),
    ensures sweeps::total(w.span)==Some(sum(p)),
{
    let a=w.before;let b=w.after;let c=w.span;let inv=a.invocation;
    let pre=c.runs.subrange(a.capture.begin,a.capture.end);
    let r=c.runs.subrange(c.begin,c.end);
    assert(c.runs.subrange(b.capture.begin,b.capture.end) =~= pre+r);
    stop::service(a);stop::service(b);
    append(c.d.service,inv,pre,r);
    if let Some(g)=w.grant {
        outside::charge(c,inv,g);
        return;
    }
    if let Some(ns)=w.task_prices {
        host_sum(c,pmu::keys(c.terminal),ns);
        pmu::partition(c.d,c.h,c.terminal,r);
    }
    sweeps::physical(c.d,c.h,c.terminal,c.runs,c.begin,c.end,c.open,c.close);
}
pub proof fn alone(w:Window)
    requires aligned(w),w.grant==Some(outside::idle()),outside::alone(w.span,w.before.invocation),
    ensures sweeps::total(w.span).is_some(),
        stop::generator(w.before)+sweeps::total(w.span).unwrap()==stop::generator(w.after),
{
    let a=w.before;let b=w.after;let c=w.span;let inv=a.invocation;
    let pre=c.runs.subrange(a.capture.begin,a.capture.end);let r=c.runs.subrange(c.begin,c.end);
    assert(c.runs.subrange(b.capture.begin,b.capture.end) =~= pre+r);
    stop::service(a);stop::service(b);append(c.d.service,inv,pre,r);
    outside::pure(c,inv);outside::charge(c,inv,outside::idle());
}
// These sufficient conditions price the generator component of a public
// quote without presupposing equal endpoint cursors or a future signature
// for the scheduler case.
pub proof fn funded_generator(w:Window,q:nat)
    requires aligned(w),stop::funded(w.before,w.after,q),
    ensures stop::generator(w.before)+
        pmu::service_floor::residual::grants::debit(stop::generator(w.before),q)==stop::generator(w.after),
{stop::grant(w.before,w.after,q);}

pub proof fn milestone_generator(w:Window,s:pmu::wire_stops::Session,i:nat,j:nat)
    requires aligned(w),i<=j,pmu::wire_stops::linked(s),
        pmu::wire_stops::matches_stop(s,i,w.before),pmu::wire_stops::matches_stop(s,j,w.after),
    ensures j<=s.lower || i>=s.first_byte ==> stop::generator(w.before)==stop::generator(w.after),
        i<=s.lower && j>=s.first_byte ==> stop::generator(w.before)+2_015_148_178_841==stop::generator(w.after),
{
    pmu::wire_stops::marker(s,i,w.before);pmu::wire_stops::marker(s,j,w.after);
}
// A completed generator can be priced on a trace ending in failure. Each
// classification uses only the service events observed in its own prefix.
pub proof fn lifecycle_generator(w:Window)
    requires aligned(w),
    ensures ({
        let a=w.before;let b=w.after;
        let av=a.events;let bv=b.events;
        let before=cut::credit::unsigned::seen(av,av.len(),cut::credit::cut::Event::BeginGenerate);
        let entered=cut::credit::unsigned::seen(bv,bv.len(),cut::credit::cut::Event::BeginGenerate);
        let returned=cut::credit::unsigned::seen(bv,bv.len(),cut::credit::cut::Event::EndGenerate);
        let skipped=cut::credit::unsigned::seen(bv,bv.len(),cut::credit::cut::Event::Skip);
        &&& !before && (!entered || skipped) ==> stop::generator(a)==stop::generator(b)==0
        &&& !before && returned ==> stop::generator(a)+2_015_148_178_841==stop::generator(b)
    }),
{
    let a=w.before;let b=w.after;
    cut::credit::unsigned::classify(a.states,a.events,a.points,a.events.len());
    cut::credit::unsigned::classify(b.states,b.events,b.points,b.events.len());
    assert(cut::credit::ordinal(cut::credit::begin())==0 &&
        cut::credit::ordinal(cut::credit::end())==2_015_148_178_841) by(compute_only);
}
pub type PublicPrice<L,A,G>=spec_fn(L,A,Released<G>)->(L,Price);
pub open spec fn accountant<L,A,G>(price:PublicPrice<L,A,G>)->Step<L,A,G> {
    |l:L,a:A,p:Wire<G>| {let z=price(l,a,strip(p));(z.0,sum(z.1))}
}
pub type Witness<S,U,A,C>=spec_fn(S,U,A,C)->Option<Window>;
pub open spec fn checked<S,C,U,A,L,G>(w:j::World<S,C,Released<G>,U,A>,inc:Actual<S,U,A,C>,
    witness:Witness<S,U,A,C>,price:PublicPrice<L,A,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,
    s:S,l:Ledger<L>,h:j::History<Wire<G>>,t:Seq<C>)->bool decreases t.len(),
{
    if t.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
        let p=w(s,cmd.0,a,t[0]).1;let observation=witness(s,cmd.0,a,t[0]);
        let x=observation.unwrap();let step=accountant(price);
        let next=j::advance(metered(protocol(w),step),host,(s,l),h,cmd,t[0]);
        &&& observation.is_some() && aligned(x) && prices(x,price(l.local,a,p).1)
        &&& sweeps::total(x.span)==Some(inc(s,cmd.0,a,t[0]))
        &&& checked(w,inc,witness,price,env,host,next.0.0,next.0.1,h.push(next.1),t.skip(1))
    }
}
pub proof fn application<S,C,U,A,L,G>(w:j::World<S,C,Released<G>,U,A>,inc:Actual<S,U,A,C>,
    witness:Witness<S,U,A,C>,price:PublicPrice<L,A,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,
    s:S,l:Ledger<L>,h:j::History<Wire<G>>,t:Seq<C>)
    requires checked(w,inc,witness,price,env,host,s,l,h,t),
    ensures reached(w,inc,accountant(price),env,host,s,l,h,t),
        j::run(physical_world(w,inc),env,host,(s,l.work),h,t)==
        j::run(metered(protocol(w),accountant(price)),env,host,(s,l),h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let p=w(s,cmd.0,a,t[0]).1;
        let x=witness(s,cmd.0,a,t[0]).unwrap();let step=accountant(price);
        increment(x,price(l.local,a,p).1);
        assert(strip(bare(p))==p);
        let next=j::advance(metered(protocol(w),step),host,(s,l),h,cmd,t[0]);
        application(w,inc,witness,price,env,host,next.0.0,next.0.1,h.push(next.1),t.skip(1));
    }
    realize(w,inc,accountant(price),env,host,s,l,h,t);
}
pub open spec fn missing<S,C,U,A,L,G>(w:j::World<S,C,Released<G>,U,A>,inc:Actual<S,U,A,C>,
    witness:Witness<S,U,A,C>,price:PublicPrice<L,A,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,
    l:Ledger<L>,law:prob::Law<(S,Seq<C>)>)->nat {
    prob::expectation(law,|z:(S,Seq<C>)| if checked(w,inc,witness,price,env,host,z.0,l,seq![],z.1) {0} else {1})
}
proof fn monotone<X>(law:prob::Law<X>,a:spec_fn(X)->nat,b:spec_fn(X)->nat)
    requires forall|x:X| #[trigger] a(x)<=b(x),
    ensures prob::expectation(law,a)<=prob::expectation(law,b),
    decreases law.len(),
{
    if law.len()>0 {
        monotone(law.drop_last(),a,b);
        let x=law.last().0;let w=law.last().1;
        assert(w*a(x)<=w*b(x)) by(nonlinear_arith) requires a(x)<=b(x);
    }
}
pub proof fn uncovered<S,C,U,A,L,G>(w:j::World<S,C,Released<G>,U,A>,inc:Actual<S,U,A,C>,
    witness:Witness<S,U,A,C>,price:PublicPrice<L,A,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,
    test:j::Test<Wire<G>>,l:Ledger<L>,law:prob::Law<(S,Seq<C>)>)
    ensures totals(w,inc,accountant(price),env,host,test,l,law).2
        <=missing(w,inc,witness,price,env,host,l,law),
{
    let step=accountant(price);let empty:j::History<Wire<G>>=seq![];
    let a=|z:(S,Seq<C>)|score(w,inc,step,env,host,test,l,z).2;
    let b=|z:(S,Seq<C>)|if checked(w,inc,witness,price,env,host,z.0,l,empty,z.1) {0nat} else {1nat};
    assert forall|z:(S,Seq<C>)| #[trigger] a(z)<=b(z) by {
        if b(z)==0 {application(w,inc,witness,price,env,host,z.0,l,empty,z.1);}
    }
    monotone(law,a,b);
    let f=|z:(S,Seq<C>)|score(w,inc,step,env,host,test,l,z);
    let third=|z:(S,Seq<C>)|f(z).2;
    assert(third =~= a);
    assert(totals(w,inc,step,env,host,test,l,law).2==prob::expectation(law,third));
    assert(missing(w,inc,witness,price,env,host,l,law)==prob::expectation(law,b));
}
// A missing witness at several adaptive stops is charged once on that seed.
// The protocol term is the existing count-free application comparison.
pub proof fn comparison<S,C,T,K,U,A,L,G>(r:j::World<S,C,Released<G>,U,A>,i:j::World<T,K,Released<G>,U,A>,
    rc:Actual<S,U,A,C>,ic:Actual<T,U,A,K>,rw:Witness<S,U,A,C>,iw:Witness<T,U,A,K>,
    price:PublicPrice<L,A,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,test:j::Test<Wire<G>>,
    l:Ledger<L>,rl:prob::Law<(S,Seq<C>)>,il:prob::Law<(T,Seq<K>)>,eps:nat)
    requires ({
        let step=accountant(price);let x=totals(r,rc,step,env,host,test,l,rl);let y=totals(i,ic,step,env,host,test,l,il);
        let m=prob::weight(rl);let n=prob::weight(il);
        &&& m>0 && n>0 && x.1*n<=y.1*m+eps && y.1*m<=x.1*n+eps
    }),
    ensures ({
        let step=accountant(price);let x=totals(r,rc,step,env,host,test,l,rl);let y=totals(i,ic,step,env,host,test,l,il);
        let m=prob::weight(rl);let n=prob::weight(il);
        let loss=eps+missing(r,rc,rw,price,env,host,l,rl)*n+missing(i,ic,iw,price,env,host,l,il)*m;
        &&& x.0*n<=y.0*m+loss && y.0*m<=x.0*n+loss
    }),
{
    let step=accountant(price);
    super::compare(r,i,rc,ic,step,env,host,test,l,rl,il,eps);
    uncovered(r,rc,rw,price,env,host,test,l,rl);uncovered(i,ic,iw,price,env,host,test,l,il);
    let x=totals(r,rc,step,env,host,test,l,rl);let y=totals(i,ic,step,env,host,test,l,il);
    let a=missing(r,rc,rw,price,env,host,l,rl);let b=missing(i,ic,iw,price,env,host,l,il);
    let m=prob::weight(rl);let n=prob::weight(il);
    assert(x.2*n<=a*n && y.2*m<=b*m) by(nonlinear_arith) requires x.2<=a,y.2<=b;
}
}
