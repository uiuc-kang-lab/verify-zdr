//! Public uniform target jitter under bounded, possibly correlated dispatch lateness.
use crate::recipient_probes as p;
use crate::release_jitter as j;
use vstd::prelude::*;

verus! {
pub type Policy=spec_fn(Seq<p::Reply>)->Option<(nat,p::Cmd)>;
pub struct State { pub h:Seq<p::Reply>,pub used:nat,pub last:nat }
pub open spec fn time(s:State,t:nat)->nat {if t<s.last {s.last} else {t}}
pub open spec fn due(target:Option<nat>,t:nat)->bool { match target {Some(x)=>x<=t,None=>false} }
pub open spec fn step(s:State,d:Seq<u8>,w:Option<nat>,c:Option<nat>,t:nat,q:p::Cmd)->State {
    let k=if due(c,t) {2nat} else if due(w,t) {1nat} else {0nat};
    let r=p::result(d,s.used,k,q);State{h:s.h.push(r),used:s.used+p::consumed(r),last:t}
}
pub open spec fn run(policy:Policy,s:State,d:Seq<u8>,w:Option<nat>,c:Option<nat>,n:nat)->Seq<p::Reply>
    decreases n,
{
    if n==0 {s.h} else {match policy(s.h) {None=>s.h,Some((at,q))=>{
        run(policy,step(s,d,w,c,time(s,at),q),d,w,c,(n-1) as nat)
    }}}
}

// Stop at the first probe on or after x. Later probes cannot move back
// into the half-open uncertainty interval [x,x+late).
pub open spec fn exposed(policy:Policy,s:State,d:Seq<u8>,w:Option<nat>,c:Option<nat>,n:nat,x:nat,late:nat)->bool
    decreases n,
{
    n>0 && match policy(s.h) {None=>false,Some((at,q))=>{
        let t=time(s,at);
        if t>=x {t<x+late} else {
            exposed(policy,step(s,d,w,c,t,q),d,w,c,(n-1) as nat,x,late)
        }
    }}
}

pub proof fn missed(policy:Policy,s:State,d:Seq<u8>,w:nat,c:nat,aw:nat,ac:nat,dw:nat,dc:nat,n:nat)
    requires w<=c,w<=aw<=w+dw,c<=ac<=c+dc,aw<=ac,
        !exposed(policy,s,d,None,None,n,w,dw),
        !exposed(policy,s,d,Some(w),None,n,c,dc),
    ensures run(policy,s,d,Some(w),Some(c),n)==run(policy,s,d,Some(aw),Some(ac),n),
    decreases n,
{
    if n>0 {
        if let Some((at,q))=policy(s.h) {
            let t=time(s,at);let next=step(s,d,Some(w),Some(c),t,q);
            assert(next==step(s,d,Some(aw),Some(ac),t,q));
            if t<w {assert(next==step(s,d,None,None,t,q));}
            if t<c {assert(next==step(s,d,Some(w),None,t,q));}
            missed(policy,next,d,w,c,aw,ac,dw,dc,(n-1) as nat);
        }
    }
}

// The reference path for a not-yet-observed write suppresses both
// transitions. For close, suppress only close, retaining the nominal
// write. Neither path consults the target whose exposure it counts.
pub open spec fn probes(policy:Policy,s:State,d:Seq<u8>,w:Option<nat>,n:nat)->Seq<nat>
    decreases n,
{
    if n==0 {Seq::empty()} else {match policy(s.h) {None=>Seq::empty(),Some((at,q))=>{
        let t=time(s,at);
        seq![t]+probes(policy,step(s,d,w,None,t,q),d,w,(n-1) as nat)
    }}}
}
pub open spec fn hit(times:Seq<nat>,x:nat,late:nat)->bool decreases times.len() {
    times.len()>0 && (x<=times[0]<x+late || hit(times.drop_first(),x,late))
}
pub proof fn cover(policy:Policy,s:State,d:Seq<u8>,w:Option<nat>,n:nat,x:nat,late:nat)
    ensures probes(policy,s,d,w,n).len()<=n,exposed(policy,s,d,w,None,n,x,late)==>
        hit(probes(policy,s,d,w,n),x,late),
    decreases n,
{
    if n>0 {
        if let Some((at,q))=policy(s.h) {
            let t=time(s,at);let next=step(s,d,w,None,t,q);
            let tail=probes(policy,next,d,w,(n-1) as nat);
            assert((seq![t]+tail).drop_first() =~= tail);
            cover(policy,next,d,w,(n-1) as nat,x,late);
        }
    }
}
pub proof fn union_line(s:nat,n:nat,f:spec_fn(nat)->bool,g:spec_fn(nat)->bool)
    ensures j::line(s,n,|k:nat| f(k)||g(k))<=j::line(s,n,f)+j::line(s,n,g),
    decreases n,
{if n>0 {union_line(s,(n-1) as nat,f,g);}}

pub proof fn width(times:Seq<nat>,s:nat,n:nat,late:nat)
    ensures j::line(s,n,|x:nat| hit(times,x,late))<=times.len()*late,
    decreases times.len(),
{
    if times.len()>0 {
        let t=times[0];let begin=if late>t {0nat} else {(t+1-late) as nat};
        let span=j::Span{start:begin,width:(t+1-begin) as nat};
        let f=|x:nat| j::inside(span,x);let g=|x:nat| hit(times.drop_first(),x,late);
        assert((|x:nat| hit(times,x,late)) =~= (|x:nat| f(x)||g(x)));
        union_line(s,n,f,g);j::hits(s,n,span);width(times.drop_first(),s,n,late);
        assert(times.len()*late==times.drop_first().len()*late+late) by(nonlinear_arith)
            requires times.len()==times.drop_first().len()+1;
    } else {assert((|x:nat| hit(times,x,late)) =~= (|x:nat| false));zero_line(s,n);}
}
proof fn zero_line(s:nat,n:nat)
    ensures j::line(s,n,|_:nat| false)==0,
    decreases n,
{if n>0 {zero_line(s,(n-1) as nat);}}
}

verus! {
pub type Delay=spec_fn(nat,nat)->(nat,nat);
pub struct Arms {pub left:Delay,pub right:Delay}
pub open spec fn on_time(w:nat,c:nat,t:(nat,nat),dw:nat,dc:nat)->bool {
    w<=t.0<=w+dw && c<=t.1<=c+dc && t.0<=t.1
}
pub open spec fn outside(w:nat,c:nat,actual:Arms,dw:nat,dc:nat)->bool {
    !on_time(w,c,(actual.left)(w,c),dw,dc) || !on_time(w,c,(actual.right)(w,c),dw,dc)
}
pub proof fn monotone(s:nat,n:nat,f:spec_fn(nat)->bool,g:spec_fn(nat)->bool)
    requires forall|v:nat| s<=v<s+n && #[trigger] f(v) ==> g(v),
    ensures j::line(s,n,f)<=j::line(s,n,g),
    decreases n,
{if n>0 {monotone(s,(n-1) as nat,f,g);}}

proof fn row_bound(y:j::Span,w:nat,s:State,policy:Policy,d:Seq<u8>,budget:nat,actual:Arms,dw:nat,dc:nat)
    requires w<=y.start,
    ensures ({
        let different=|c:nat| diff(policy,s,d,budget,actual)(w,c);
        let extra=j::line(y.start,y.width,|c:nat| outside(w,c,actual,dw,dc));
        let wh=hit(probes(policy,s,d,None,budget),w,dw);
        &&& j::line(y.start,y.width,different)<=extra+(if wh {y.width} else {0nat})+budget*dc
    }),
{
    let times=probes(policy,s,d,Some(w),budget);
    let wh=hit(probes(policy,s,d,None,budget),w,dw);
    let f=|c:nat| diff(policy,s,d,budget,actual)(w,c);
    let close=|c:nat| hit(times,c,dc);let extra=|c:nat| outside(w,c,actual,dw,dc);
    if wh {max_line(y.start,y.width,f);}
    else {
        assert forall|c:nat| y.start<=c<y.start+y.width && #[trigger] f(c) implies extra(c)||close(c) by {
            cover(policy,s,d,None,budget,w,dw);cover(policy,s,d,Some(w),budget,c,dc);
            if !extra(c) && !close(c) {
                let (a,b)=(actual.left)(w,c);let (u,v)=(actual.right)(w,c);
                missed(policy,s,d,w,c,a,b,dw,dc,budget);
                missed(policy,s,d,w,c,u,v,dw,dc,budget);
            }
        }
        monotone(y.start,y.width,f,|c:nat| extra(c)||close(c));union_line(y.start,y.width,extra,close);
        width(times,y.start,y.width,dc);cover(policy,s,d,Some(w),budget,0,dc);
        assert(times.len()*dc<=budget*dc) by(nonlinear_arith) requires times.len()<=budget;
    }
}
pub proof fn max_line(s:nat,n:nat,f:spec_fn(nat)->bool)
    ensures j::line(s,n,f)<=n,
    decreases n,
{if n>0 {max_line(s,(n-1) as nat,f);}}

pub open spec fn diff(policy:Policy,s:State,d:Seq<u8>,budget:nat,actual:Arms)->j::Test {
    |w:nat,c:nat| {let (a,b)=(actual.left)(w,c);let (u,v)=(actual.right)(w,c);
        run(policy,s,d,Some(u),Some(v),budget)!=run(policy,s,d,Some(a),Some(b),budget)}
}
proof fn sum_rows(x:nat,n:nat,y:j::Span,policy:Policy,s:State,d:Seq<u8>,budget:nat,actual:Arms,dw:nat,dc:nat)
    requires x+n<=y.start,
    ensures ({
        let costs=j::grid(x,n,y,|w:nat,c:nat| outside(w,c,actual,dw,dc));
        let writes=j::line(x,n,|w:nat| hit(probes(policy,s,d,None,budget),w,dw));
        &&& j::grid(x,n,y,diff(policy,s,d,budget,actual))<=costs+writes*y.width+n*(budget*dc)
    }),
    decreases n,
{
    let bad=|w:nat| hit(probes(policy,s,d,None,budget),w,dw);
    if n>0 {
        let k=(n-1) as nat;sum_rows(x,k,y,policy,s,d,budget,actual,dw,dc);
        row_bound(y,x+k,s,policy,d,budget,actual,dw,dc);
        let b=j::line(x,k,bad);
        let f=diff(policy,s,d,budget,actual);
        let g=|w:nat,c:nat| outside(w,c,actual,dw,dc);
        let a=x+k;
        assert(j::grid(x,n,y,f)==j::grid(x,k,y,f)+j::line(y.start,y.width,|c:nat| f(a,c)));
        assert(j::grid(x,n,y,g)==j::grid(x,k,y,g)+j::line(y.start,y.width,|c:nat| g(a,c)));
        assert((|c:nat| g(a,c)) =~= (|c:nat| outside(a,c,actual,dw,dc)));
        assert(j::line(x,n,bad)==b+(if bad(a) {1nat} else {0nat}));
        assert((b+1)*y.width==b*y.width+y.width && n*(budget*dc)==k*(budget*dc)+budget*dc)
            by(nonlinear_arith) requires n==k+1;
    } else {assert(0nat*y.width==0 && 0nat*(budget*dc)==0) by(nonlinear_arith);}
}

// Conditional on a common EOF origin and fixed genuine record. Nominal
// ticket pair is independent and uniform. Dispatch lateness may depend
// arbitrarily on both tickets. Every out-of-envelope ticket is charged.
pub proof fn adaptive_bound(t:j::Targets,policy:Policy,s:State,d:Seq<u8>,budget:nat,actual:Arms,dw:nat,dc:nat)
    requires t.write.start+t.write.width<=t.close.start,
    ensures ({
        let outside_count=j::count(t,|w:nat,c:nat| outside(w,c,actual,dw,dc));
        &&& j::count(t,diff(policy,s,d,budget,actual))<=outside_count+
            budget*dw*t.close.width+t.write.width*(budget*dc)
    }),
{
    sum_rows(t.write.start,t.write.width,t.close,policy,s,d,budget,actual,dw,dc);
    let ts=probes(policy,s,d,None,budget);cover(policy,s,d,None,budget,0,dw);
    width(ts,t.write.start,t.write.width,dw);
    let q=j::line(t.write.start,t.write.width,|w:nat| hit(ts,w,dw));
    assert(q<=budget*dw) by(nonlinear_arith) requires q<=ts.len()*dw,ts.len()<=budget;
    assert(q*t.close.width<=budget*dw*t.close.width) by(nonlinear_arith) requires q<=budget*dw;
}
}

verus! {
pub proof fn advantage(t:j::Targets,policy:Policy,s:State,d:Seq<u8>,budget:nat,actual:Arms,dw:nat,dc:nat,
    test:spec_fn(Seq<p::Reply>)->bool)
    requires t.write.start+t.write.width<=t.close.start,
    ensures ({
        let x=j::count(t,|w:nat,c:nat| {let (a,b)=(actual.left)(w,c);test(run(policy,s,d,Some(a),Some(b),budget))});
        let y=j::count(t,|w:nat,c:nat| {let (a,b)=(actual.right)(w,c);test(run(policy,s,d,Some(a),Some(b),budget))});
        let q=j::count(t,|w:nat,c:nat| outside(w,c,actual,dw,dc));
        let cost=q+budget*dw*t.close.width+t.write.width*(budget*dc);
        &&& x<=y+cost && y<=x+cost
    }),
{
    let a=|w:nat,c:nat| {let (x,y)=(actual.left)(w,c);test(run(policy,s,d,Some(x),Some(y),budget))};
    let b=|w:nat,c:nat| {let (x,y)=(actual.right)(w,c);test(run(policy,s,d,Some(x),Some(y),budget))};
    assert(j::shared(t,t)==t);
    j::padded(t,t,a,b,diff(policy,s,d,budget,actual));
    adaptive_bound(t,policy,s,d,budget,actual,dw,dc);
}
}

verus! {
// A common state machine can retain public observations and addressed
// feedback, choose future probes and stop. Fix its other coins before
// drawing the hidden targets. Only the recipient answers feed back here.
#[verifier::reject_recursive_types(S)]
pub struct Driver<S> {
    pub next:spec_fn(S)->Option<(nat,p::Cmd)>,
    pub receive:spec_fn(S,p::Reply)->S,
}
pub open spec fn replay<S>(driver:Driver<S>,initial:S,h:Seq<p::Reply>)->S decreases h.len() {
    if h.len()==0 {initial} else {(driver.receive)(replay(driver,initial,h.drop_last()),h.last())}
}
pub open spec fn policy_of<S>(driver:Driver<S>,initial:S)->Policy {
    |h:Seq<p::Reply>| (driver.next)(replay(driver,initial,h))
}
pub open spec fn drive<S>(driver:Driver<S>,state:S,d:Seq<u8>,used:nat,last:nat,w:nat,c:nat,n:nat)
    ->S decreases n,
{
    if n==0 {state} else {match (driver.next)(state) {None=>state,Some((at,cmd))=>{
        let t=if at<last {last} else {at};
        let got=p::result(d,used,p::phase(w,c,t),cmd);
        drive(driver,(driver.receive)(state,got),d,used+p::consumed(got),t,w,c,(n-1) as nat)
    }}}
}
pub proof fn reconstruct<S>(driver:Driver<S>,initial:S,s:State,d:Seq<u8>,w:nat,c:nat,n:nat)
    requires w<=c,
    ensures drive(driver,replay(driver,initial,s.h),d,s.used,s.last,w,c,n)==
        replay(driver,initial,run(policy_of(driver,initial),s,d,Some(w),Some(c),n)),
    decreases n,
{
    if n>0 {
        let policy=policy_of(driver,initial);
        if let Some((at,q))=policy(s.h) {
            let t=time(s,at);let next=step(s,d,Some(w),Some(c),t,q);
            assert(next.h.drop_last()==s.h);
            reconstruct(driver,initial,next,d,w,c,(n-1) as nat);
        }
    }
}
pub proof fn union_grid(x:nat,n:nat,y:j::Span,f:j::Test,g:j::Test)
    ensures j::grid(x,n,y,|w:nat,c:nat| f(w,c)||g(w,c))<=j::grid(x,n,y,f)+j::grid(x,n,y,g),
    decreases n,
{
    if n>0 {let k=(n-1) as nat;union_grid(x,k,y,f,g);
        let one=|c:nat| f(x+k,c);
        let two=|c:nat| g(x+k,c);
        let u=|w:nat,c:nat| f(w,c)||g(w,c);
        assert((|c:nat| u((x+n-1) as nat,c)) =~= (|c:nat| one(c)||two(c)));
        assert((|c:nat| f((x+n-1) as nat,c)) =~= one);
        assert((|c:nat| g((x+n-1) as nat,c)) =~= two);
        union_line(y.start,y.width,one,two);}
}
pub type Full<V>=spec_fn(nat,nat)->V;

// Charge original samples whose stopped views are not reproduced by the
// common driver, separately from late dispatch. A deployment application
// needs the specified original marginals and a legal ideal simulator.
pub proof fn full_views<S,V>(t:j::Targets,driver:Driver<S>,initial:S,d:Seq<u8>,budget:nat,actual:Arms,
    left:Full<V>,right:Full<V>,view:spec_fn(S)->V,test:spec_fn(V)->bool,dw:nat,dc:nat)
    requires t.write.start+t.write.width<=t.close.start,
    ensures ({
        let extra=|w:nat,c:nat| {
            let (a,b)=(actual.left)(w,c);let (u,v)=(actual.right)(w,c);
            ||| outside(w,c,actual,dw,dc)
            ||| left(w,c)!=view(drive(driver,initial,d,0,0,a,b,budget))
            ||| right(w,c)!=view(drive(driver,initial,d,0,0,u,v,budget))
        };
        let cost=j::count(t,extra)+budget*dw*t.close.width+t.write.width*(budget*dc);
        let x=j::count(t,|w:nat,c:nat| test(left(w,c)));
        let y=j::count(t,|w:nat,c:nat| test(right(w,c)));
        &&& x<=y+cost && y<=x+cost
    }),
{
    let s=State{h:Seq::empty(),used:0,last:0};let policy=policy_of(driver,initial);
    let extra=|w:nat,c:nat| {
        let (a,b)=(actual.left)(w,c);let (u,v)=(actual.right)(w,c);
        outside(w,c,actual,dw,dc) ||
        left(w,c)!=view(drive(driver,initial,d,0,0,a,b,budget)) ||
        right(w,c)!=view(drive(driver,initial,d,0,0,u,v,budget))
    };
    // On residual tickets, replace both dispatches by nominal targets in
    // the auxiliary comparison, so no residual is counted twice.
    let clipped=Arms{
        left:|w:nat,c:nat| if extra(w,c) {(w,c)} else {(actual.left)(w,c)},
        right:|w:nat,c:nat| if extra(w,c) {(w,c)} else {(actual.right)(w,c)},
    };
    let diff=diff(policy,s,d,budget,clipped);
    let l=|w:nat,c:nat| test(left(w,c));let r=|w:nat,c:nat| test(right(w,c));
    // Outside the sampling grid the padded-count lemma still asks for a
    // pointwise implication. Include unordered nominal times in the mask.
    let mask=|w:nat,c:nat| extra(w,c)||w>c;
    assert forall|w:nat,c:nat| (#[trigger] l(w,c))!=r(w,c) implies mask(w,c)||diff(w,c) by {
        if !mask(w,c) {
            let (a,b)=(actual.left)(w,c);let (u,v)=(actual.right)(w,c);
            reconstruct(driver,initial,s,d,a,b,budget);reconstruct(driver,initial,s,d,u,v,budget);
        }
    }
    assert(j::shared(t,t)==t);
    j::padded(t,t,l,r,|w:nat,c:nat| mask(w,c)||diff(w,c));
    union_grid(t.write.start,t.write.width,t.close,mask,diff);
    adaptive_bound(t,policy,s,d,budget,clipped,dw,dc);
    crate::recipient_schedule::grid_order(t.write.start,t.write.width,t.close,mask,extra);
    let out=|w:nat,c:nat| outside(w,c,clipped,dw,dc);
    crate::recipient_schedule::grid_order(t.write.start,t.write.width,t.close,out,|_w:nat,_c:nat| false);
    empty_grid(t.write.start,t.write.width,t.close);
}
proof fn empty_grid(x:nat,n:nat,y:j::Span)
    ensures j::grid(x,n,y,|_w:nat,_c:nat| false)==0,
    decreases n,
{if n>0 {let f=|_w:nat,_c:nat| false;
    assert((|c:nat| f((x+n-1) as nat,c)) =~= (|_:nat| false));
    empty_grid(x,(n-1) as nat,y);zero_line(y.start,y.width);}}
}
