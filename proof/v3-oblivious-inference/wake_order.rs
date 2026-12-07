//! Count recipient uncertainty by completed public wake calls.
use crate::adaptive_dispatch as a;
use crate::recipient_probes as p;
use crate::release_jitter as j;
use crate::release_slots as slots;
use vstd::prelude::*;

verus! {
// Entries are ordered event positions. They can include an ordinal to
// resolve equal clock readings. A probe has seen exactly g wake returns.
pub open spec fn cut(returns:Seq<nat>,g:nat,t:nat)->bool {
    g<=returns.len() && forall|k:int| 0<=k<returns.len() ==>
        ((#[trigger] returns[k])<=t)==(k<g)
}
pub open spec fn bracket(returns:Seq<nat>,g:nat,event:nat)->bool {
    0<g<returns.len() && returns[g as int-1]<=event<returns[g as int]
}
pub proof fn physical_phase(returns:Seq<nat>,w:nat,c:nat,write:nat,close:nat,g:nat,t:nat)
    requires w<c,bracket(returns,w,write),bracket(returns,c,close),
        cut(returns,g,t),g!=w,g!=c,
    ensures p::phase(w,c,g)==p::phase(write,close,t),
{
    assert((returns[w as int-1]<=t)==(w-1<g));
    assert((returns[w as int]<=t)==(w<g));
    assert((returns[c as int-1]<=t)==(c-1<g));
    assert((returns[c as int]<=t)==(c<g));
}

// Inside an active release slot the original arm may return any reply.
// At all other cuts the public wake count determines the pipe phase.
pub type During=spec_fn(Seq<p::Reply>,nat,p::Cmd)->p::Reply;
pub open spec fn run(policy:a::Policy,s:a::State,d:Seq<u8>,w:nat,c:nat,
    during:During,n:nat)->Seq<p::Reply> decreases n,
{
    if n==0 {s.h} else {match policy(s.h) {None=>s.h,Some((at,cmd))=>{
        let g=a::time(s,at);
        let reply=if g==w || g==c {during(s.h,g,cmd)}
            else {p::result(d,s.used,p::phase(w,c,g),cmd)};
        run(policy,a::State{h:s.h.push(reply),last:g,used:s.used+p::consumed(reply)},d,w,c,during,(n-1) as nat)
    }}}
}
proof fn unaffected(policy:a::Policy,s:a::State,d:Seq<u8>,w:nat,c:nat,during:During,n:nat)
    requires w<c,!a::exposed(policy,s,d,None,None,n,w,1),
        !a::exposed(policy,s,d,Some(w),None,n,c,1),
    ensures run(policy,s,d,w,c,during,n)==a::run(policy,s,d,Some(w),Some(c),n),
    decreases n,
{
    if n>0 {
        if let Some((at,cmd))=policy(s.h) {
            let g=a::time(s,at);let next=a::step(s,d,Some(w),Some(c),g,cmd);
            // If a cut strictly passed either release, all later counts
            // stay past it. The recursive exposed predicate captures this.
            if g<w {assert(next==a::step(s,d,None,None,g,cmd));}
            if g<c {assert(next==a::step(s,d,Some(w),None,g,cmd));}
            unaffected(policy,next,d,w,c,during,(n-1) as nat);
        }
    }
}
pub open spec fn indices(g:Seq<nat>,base:nat)->Seq<nat> decreases g.len() {
    if g.len()==0 {Seq::empty()} else {
        let i=if g[0]<base {1024nat} else {(g[0]-base) as nat};
        seq![i]+indices(g.drop_first(),base)
    }
}
proof fn hit_index(g:Seq<nat>,base:nat,i:nat)
    ensures indices(g,base).len()==g.len(),
        a::hit(g,base+i,1) ==> a::hit(indices(g,base),i,1),
    decreases g.len(),
{
    if g.len()>0 {
        hit_index(g.drop_first(),base,i);
        assert(indices(g,base).drop_first() =~= indices(g.drop_first(),base));
    }
}

pub type Within=spec_fn(nat,nat)->During;
pub open spec fn model<S,V>(driver:a::Driver<S>,initial:S,d:Seq<u8>,n:nat,
    within:Within,view:spec_fn(nat,nat,S)->V)->a::Full<V> {
    |w:nat,c:nat| {
        let s=a::State{h:Seq::empty(),used:0,last:0};
        let h=run(a::policy_of(driver,initial),s,d,1+w,1026+c,within(w,c),n);
        view(w,c,a::replay(driver,initial,h))
    }
}
pub proof fn full_views<S,V>(driver:a::Driver<S>,initial:S,d:Seq<u8>,n:nat,
    lw:Within,rw:Within,left:a::Full<V>,right:a::Full<V>,view:spec_fn(nat,nat,S)->V,test:spec_fn(V)->bool)
    ensures ({
        let bad=|w:nat,c:nat| left(w,c)!=model(driver,initial,d,n,lw,view)(w,c) ||
            right(w,c)!=model(driver,initial,d,n,rw,view)(w,c);
        let cost=j::count(slots::domain(),bad)+2048*n;
        let x=j::count(slots::domain(),|w:nat,c:nat| test(left(w,c)));
        let y=j::count(slots::domain(),|w:nat,c:nat| test(right(w,c)));
        &&& x<=y+cost && y<=x+cost
    }),
{
    let s=a::State{h:Seq::empty(),used:0,last:0};let policy=a::policy_of(driver,initial);
    let before=a::probes(policy,s,d,None,n);let wp=indices(before,1);
    let close=|w:nat| a::probes(policy,s,d,Some(1+w),n);
    let cp=|w:nat| indices(close(w),1026);
    let bad=|w:nat,c:nat| left(w,c)!=model(driver,initial,d,n,lw,view)(w,c) ||
        right(w,c)!=model(driver,initial,d,n,rw,view)(w,c);
    let l=|w:nat,c:nat| test(left(w,c));let r=|w:nat,c:nat| test(right(w,c));
    let diff=|w:nat,c:nat| l(w,c)!=r(w,c);
    hit_index(before,1,0);a::cover(policy,s,d,None,n,0,1);
    assert forall|w:nat| w<1024 implies (#[trigger] cp(w)).len()<=n by {
        hit_index(close(w),1026,0);a::cover(policy,s,d,Some(1+w),n,0,1);
    }
    assert forall|w:nat,c:nat| w<1024 && c<1024 && #[trigger] diff(w,c) implies
        bad(w,c)||a::hit(wp,w,1)||a::hit(cp(w),c,1) by {
        hit_index(before,1,w);hit_index(close(w),1026,c);
        a::cover(policy,s,d,None,n,1+w,1);a::cover(policy,s,d,Some(1+w),n,1026+c,1);
        if !a::hit(wp,w,1) && !a::hit(cp(w),c,1) {
            unaffected(policy,s,d,1+w,1026+c,lw(w,c),n);
            unaffected(policy,s,d,1+w,1026+c,rw(w,c),n);
        }
    }
    slots::count_cover(1024,n,wp,cp,1,1,bad,diff);a::width(wp,0,1024,1);
    let t=slots::domain();assert(j::shared(t,t)==t);j::padded(t,t,l,r,diff);
}
}

verus! {
// Each original sampler retains private state T. S is the state projected
// to the common public/recipient driver and may retain the entire transcript.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub struct Source<T,S> {
    pub project:spec_fn(T)->S,
    pub next:spec_fn(T)->Option<(nat,p::Cmd)>,
    pub reply:spec_fn(T)->p::Reply,
    pub advance:spec_fn(T)->T,
}
pub open spec fn finish<T,S>(src:Source<T,S>,t:T,n:nat)->T decreases n {
    if n==0 || (src.next)(t).is_none() {t} else {finish(src,(src.advance)(t),(n-1) as nat)}
}
pub open spec fn after<T,S>(src:Source<T,S>,t:T,k:nat)->T decreases k {
    if k==0 {t} else {(src.advance)(after(src,t,(k-1) as nat))}
}
pub open spec fn inside<T,S>(src:Source<T,S>,initial:T)->During {
    |h:Seq<p::Reply>,g:nat,cmd:p::Cmd| (src.reply)(after(src,initial,h.len()))
}
pub open spec fn deviation<T,S>(src:Source<T,S>,driver:a::Driver<S>,t:T,d:Seq<u8>,
    used:nat,last:nat,w:nat,c:nat,n:nat)->bool decreases n,
{
    n>0 && (((src.next)(t)!=(driver.next)((src.project)(t))) || match (src.next)(t) {
        None=>false,
        Some((g,cmd))=>{
            let r=(src.reply)(t);let u=(src.advance)(t);
            ||| g<last
            ||| g!=w && g!=c && r!=p::result(d,used,p::phase(w,c,g),cmd)
            ||| (src.project)(u)!=(driver.receive)((src.project)(t),r)
            ||| deviation(src,driver,u,d,used+p::consumed(r),g,w,c,(n-1) as nat)
        }
    })
}

proof fn follows<T,S>(src:Source<T,S>,driver:a::Driver<S>,root:T,t:T,initial:S,s:a::State,
    d:Seq<u8>,w:nat,c:nat,n:nat)
    requires t==after(src,root,s.h.len()),(src.project)(t)==a::replay(driver,initial,s.h),
        !deviation(src,driver,t,d,s.used,s.last,w,c,n),
    ensures (src.project)(finish(src,t,n))==a::replay(driver,initial,
        run(a::policy_of(driver,initial),s,d,w,c,inside(src,root),n)),
    decreases n,
{
    if n>0 {
        if let Some((g,cmd))=(src.next)(t) {
            let r=(src.reply)(t);let h=s.h.push(r);
            assert(h.drop_last()==s.h);
            let next=a::State{h,used:s.used+p::consumed(r),last:g};
            follows(src,driver,root,(src.advance)(t),initial,next,d,w,c,(n-1) as nat);
        }
    }
}

pub proof fn original_views<L,R,S,V>(ls:Source<L,S>,rs:Source<R,S>,lt:a::Full<L>,rt:a::Full<R>,
    driver:a::Driver<S>,initial:S,d:Seq<u8>,n:nat,view:spec_fn(nat,nat,S)->V,test:spec_fn(V)->bool)
    ensures ({
        let mismatch=|w:nat,c:nat| {
            ||| (ls.project)(lt(w,c))!=initial || (rs.project)(rt(w,c))!=initial
            ||| deviation(ls,driver,lt(w,c),d,0,0,w+1,c+1026,n)
            ||| deviation(rs,driver,rt(w,c),d,0,0,w+1,c+1026,n)
        };
        let domain=slots::domain();
        let cost=j::count(domain,mismatch)+n*2048;
        let x=j::count(domain,|w:nat,c:nat| test(view(w,c,(ls.project)(finish(ls,lt(w,c),n)))));
        let y=j::count(domain,|w:nat,c:nat| test(view(w,c,(rs.project)(finish(rs,rt(w,c),n)))));
        &&& x<=y+cost && y<=x+cost
    }),
{
    let s=a::State{h:Seq::empty(),used:0,last:0};
    let l=|w:nat,c:nat| view(w,c,(ls.project)(finish(ls,lt(w,c),n)));
    let r=|w:nat,c:nat| view(w,c,(rs.project)(finish(rs,rt(w,c),n)));
    let lw=|w:nat,c:nat| inside(ls,lt(w,c));let rw=|w:nat,c:nat| inside(rs,rt(w,c));
    let bad=|w:nat,c:nat| l(w,c)!=model(driver,initial,d,n,lw,view)(w,c) ||
        r(w,c)!=model(driver,initial,d,n,rw,view)(w,c);
    let mismatch=|w:nat,c:nat| {
        ||| (ls.project)(lt(w,c))!=initial || (rs.project)(rt(w,c))!=initial
        ||| deviation(ls,driver,lt(w,c),d,0,0,w+1,c+1026,n)
        ||| deviation(rs,driver,rt(w,c),d,0,0,w+1,c+1026,n)
    };
    assert forall|w:nat,c:nat| #[trigger] bad(w,c) implies mismatch(w,c) by {
        if !mismatch(w,c) {
            follows(ls,driver,lt(w,c),lt(w,c),initial,s,d,w+1,c+1026,n);
            follows(rs,driver,rt(w,c),rt(w,c),initial,s,d,w+1,c+1026,n);
        }
    }
    crate::recipient_schedule::grid_order(0,1024,slots::domain().close,bad,mismatch);
    full_views(driver,initial,d,n,lw,rw,l,r,view,test);
    assert((|w:nat,c:nat| test(l(w,c))) =~=
        (|w:nat,c:nat| test(view(w,c,(ls.project)(finish(ls,lt(w,c),n))))));
    assert((|w:nat,c:nat| test(r(w,c))) =~=
        (|w:nat,c:nat| test(view(w,c,(rs.project)(finish(rs,rt(w,c),n))))));
}
}
