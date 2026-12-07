//! Exact observation after an independent uniform integer delay at a reached checkpoint.
use crate::release_jitter::{self as jitter, Span};
use vstd::prelude::*;

verus! {
// Moving a uniform window by d can change at most d of its n votes for any
// final test, including a test that runs a shared continuation at the target.
proof fn shifted(base:nat, n:nat, d:nat, test:spec_fn(nat)->bool)
    requires d<=n,
    ensures jitter::line(base,n,test)<=jitter::line(base+d,n,test)+d,
        jitter::line(base+d,n,test)<=jitter::line(base,n,test)+d,
{
    let middle=(n-d) as nat;
    jitter::line_split(base,d,middle,test);
    jitter::line_split(base+d,middle,d,test);
    jitter::line_bounds(base,d,test);
    jitter::line_bounds(base+n,d,test);
}

// Without access to the actual pre-padding delay x, independently choose
// either endpoint with probability one half, then take n equiprobable slots.
pub proof fn midpoint(base:nat,n:nat,span:nat,x:nat,test:spec_fn(nat)->bool)
    requires x<=span<=n, n>0,
    ensures ({
        let actual=2*jitter::line(base+x,n,test);
        let sim=jitter::line(base,n,test)+jitter::line(base+span,n,test);
        &&& actual<=sim+span && sim<=actual+span
    }),
{
    shifted(base,n,x,test);
    shifted(base+x,n,(span-x) as nat,test);
}

// At either extreme, count a membership test for the first interval. Its
// acceptance changes by span/n, hence any simulator loses at least half
// that distance against one of these two permissible laws.
pub proof fn optimal(base:nat,n:nat,span:nat,sim_yes:nat,denom:nat)
    requires span<=n, n>0, denom>0, sim_yes<=denom,
    ensures ({
        let window=Span{start:base,width:n};
        let test=|t:nat| jitter::inside(window,t);
        let low=denom*jitter::line(base,n,test);
        let high=denom*jitter::line(base+span,n,test);
        let sim=sim_yes*n;
        &&& 2*(low-sim)>=denom*span || 2*(sim-high)>=denom*span
    }),
{
    let w=Span{start:base,width:n};
    jitter::hits(base,n,w);
    jitter::hits(base+span,n,w);
    assert(jitter::overlap(w,w).width==n);
    assert(jitter::overlap(Span{start:base+span,width:n},w).width==n-span);
    assert(denom*n-denom*((n-span) as nat)==denom*span) by(nonlinear_arith)
        requires span<=n;
}

// An arbitrary one-tick error *after* padding need not preserve the bound.
// Two allowed delivery rules round the very same target up to even or odd.
pub proof fn last_tick(target:nat)
    ensures ({
        let even=target+target%2;
        let odd=target+(1-target%2);
        &&& target<=even<=target+1 && target<=odd<=target+1
        &&& even%2==0 && odd%2==1
    }),
{
    if target%2==0 { assert((target+1)%2==1) by(nonlinear_arith) requires target%2==0; }
    else { assert((target+1)%2==0) by(nonlinear_arith) requires target%2==1; }
}
}

verus! {
// Charge differences in the full observed continuation, including timing of
// actual delivery, stops, private recipient effects and any extra timestamps.
// V can be an adaptive stopped history. The comparison is per prefix and
// remaining continuation seed, before the independent uniform padding draw.
pub proof fn stopped_view<V>(base:nat,n:nat,span:nat,x:nat,
    actual:spec_fn(nat)->V, continuation:spec_fn(nat)->V, test:spec_fn(V)->bool)
    requires x<=span<=n, n>0,
    ensures ({
        let start=base+x;
        let actual_test=|t:nat| test(actual(t));
        let sim=|t:nat| test(continuation(t));
        let bad=|t:nat| actual(t)!=continuation(t);
        let left=2*jitter::line(start,n,actual_test);
        let right=jitter::line(base,n,sim)+jitter::line(base+span,n,sim);
        let bound=span+2*jitter::line(start,n,bad);
        &&& left<=right+bound && right<=left+bound
    }),
{
    let start=base+x;
    let actual_test=|t:nat| test(actual(t));
    let sim=|t:nat| test(continuation(t));
    let bad=|t:nat| actual(t)!=continuation(t);
    jitter::line_residual(start,n,actual_test,sim,bad);
    midpoint(base,n,span,x,sim);
}

// If the host sees the raw draw together with the target, subtracting one
// from the other recovers the base before padding, for every draw.
pub proof fn exposed(base:nat,x:nat,draw:nat)
    ensures (base+x+draw)-draw==base+x,
{}
}

verus! {
// The deployed padded profile anchors the notification target to the public
// checkpoint. Classification and mutex timing cannot shift that base.
pub const NOTIFICATION_WIDTH:u64 = 134217728;

pub fn notification_target(deadline:u64, draw:u32) -> (time:Option<u64>)
    ensures time == if deadline as int + draw as int % NOTIFICATION_WIDTH as int <= u64::MAX {
        Some((deadline as int + draw as int % NOTIFICATION_WIDTH as int) as u64)
    } else { None }
{
    let offset=draw & 0x07ff_ffff;
    assert((draw&0x07ff_ffffu32)==draw%134217728u32) by(bit_vector);
    deadline.checked_add(offset as u64)
}

// For each nanosecond offset there are exactly 32 preimages in a uniform
// four-byte word. These maps are inverse in both directions.
pub proof fn ticket(offset:u32, row:u32, draw:u32)
    requires offset<134217728, row<32,
    ensures (((row<<27u32)|offset)&0x07ff_ffff)==offset,
        (((row<<27u32)|offset)>>27u32)==row,
        (draw>>27u32)<32, (draw&0x07ff_ffff)<134217728,
        (((draw>>27u32)<<27u32)|(draw&0x07ff_ffff))==draw,
{
    assert((((row<<27u32)|offset)&0x07ff_ffff)==offset &&
           (((row<<27u32)|offset)>>27u32)==row) by(bit_vector)
        requires offset<134217728, row<32;
    assert((draw>>27u32)<32 && (draw&0x07ff_ffff)<134217728 &&
           (((draw>>27u32)<<27u32)|(draw&0x07ff_ffff))==draw) by(bit_vector);
}

pub open spec fn earliest(entered:nat,target:nat)->nat {
    if entered>target {entered} else {target}
}
pub open spec fn overrun(base:nat,n:nat,by:nat)->nat {
    if by<=base {0} else if by>=base+n {n} else {(by-base) as nat}
}

// Bound for the *joint* observation of the target and earliest possible
// dispatch. Entry may depend on the ticket if the cap covers that dependence.
pub proof fn public_target<V>(base:nat,n:nat,by:nat,entered:spec_fn(nat)->nat,
    after:spec_fn(nat,nat)->V, actual:spec_fn(nat)->V, test:spec_fn(V)->bool)
    requires forall|t:nat| base<=t<base+n ==> #[trigger] entered(t)<=by,
    ensures ({
        let left=|t:nat| test(actual(t));
        let right=|t:nat| test(after(t,t));
        let dev=|t:nat| actual(t)!=after(t,earliest(entered(t),t));
        let budget=overrun(base,n,by)+jitter::line(base,n,dev);
        &&& jitter::line(base,n,left)<=jitter::line(base,n,right)+budget
        &&& jitter::line(base,n,right)<=jitter::line(base,n,left)+budget
    }),
{
    let left=|t:nat| test(actual(t));
    let ideal=|t:nat| test(after(t,t));
    let model=|t:nat| test(after(t,earliest(entered(t),t)));
    let dev=|t:nat| actual(t)!=after(t,earliest(entered(t),t));
    let cap=Span{start:0,width:by};
    let late=|t:nat| jitter::inside(cap,t);
    jitter::line_residual(base,n,left,model,dev);
    // Outside the interval extend the modeled test by the ideal test. This
    // lets the comparison require an entry bound only on possible targets.
    let clipped=|t:nat| if base<=t<base+n {model(t)} else {ideal(t)};
    assert forall|t:nat| #[trigger] clipped(t)!=ideal(t) implies late(t) by {
        assert(entered(t)<=by);
    }
    jitter::line_residual(base,n,clipped,ideal,late);
    jitter::hits(base,n,cap);
    assert(jitter::overlap(Span{start:base,width:n},cap).width==overrun(base,n,by));
    agreement(base,n,model,clipped);
}

proof fn agreement(base:nat,n:nat,a:spec_fn(nat)->bool,b:spec_fn(nat)->bool)
    requires forall|t:nat| base<=t<base+n ==> (#[trigger] a(t))==b(t),
    ensures jitter::line(base,n,a)==jitter::line(base,n,b),
    decreases n,
{
    if n>0 {agreement(base,(n-1) as nat,a,b);}
}

// The floor term is attained when entry is at the cap and the receiver sees
// both the target and dispatch time. This prices an overdue target once.
pub proof fn exact_overrun(base:nat,n:nat,by:nat)
    ensures jitter::line(base,n,|t:nat| earliest(by,t)!=t)==overrun(base,n,by)
{
    let cap=Span{start:0,width:by};
    assert((|t:nat| earliest(by,t)!=t) =~= (|t:nat| jitter::inside(cap,t)));
    jitter::hits(base,n,cap);
}
}

use crate::checkpoint_timing as timing;

verus! {
// An observer that sees entry as well as the deadline can retain the entire
// entry-time distinction even if every call starts early and finishes on time.
pub proof fn visible_entry(base:nat, target:nat, a:nat, b:nat)
    requires base<=a<b<=target,
    ensures earliest(a,target)==earliest(b,target)==target,
        (a,target,earliest(a,target))!=(b,target,earliest(b,target)),
{}

// A finite conditional law of the entry time for each public target. Each row
// has the same total so that the target itself is uniform. Entry can depend on
// the target. Extra coins for common continuations may be fixed independently.
pub open spec fn entry_tests(targets:Seq<Seq<nat>>, accept:spec_fn(nat,nat)->bool) -> nat
    decreases targets.len(),
{
    if targets.len()==0 {0} else {
        let index=(targets.len()-1) as nat;
        entry_tests(targets.drop_last(),accept)
            +timing::accepted(targets.last(),|entry:nat| accept(index,entry))
    }
}

pub proof fn entry_law(targets:Seq<Seq<nat>>, width:nat, mass:nat,
    accept:spec_fn(nat,nat)->bool)
    requires width>0, mass>0,
        forall|i:int| 0<=i<targets.len() ==> (#[trigger] targets[i]).len()==width
            && timing::mass(targets[i])==mass,
    ensures ({
        let actual=width*entry_tests(targets,accept);
        let ideal=mass*timing::uniform_after(width,targets.len(),accept);
        let budget=targets.len()*(width-1)*mass;
        &&& actual<=ideal+budget && ideal<=actual+budget
    }),
    decreases targets.len(),
{
    let k=targets.len();
    if k>0 {
        let prev=targets.drop_last();
        let row=targets.last();
        let index=(k-1) as nat;
        let test=|entry:nat| accept(index,entry);
        assert forall|i:int| 0<=i<prev.len() implies (#[trigger] prev[i]).len()==width
                && timing::mass(prev[i])==mass by {assert(prev[i]==targets[i]);}
        entry_law(prev,width,mass,accept);
        assert(row==targets[index as int]);
        timing::uniform_bound(row,test);
        let x=width*entry_tests(prev,accept);
        let y=mass*timing::uniform_after(width,index,accept);
        let a=width*timing::accepted(row,test);
        let b=mass*timing::votes(width,test);
        assert(width*entry_tests(targets,accept)==x+a) by(nonlinear_arith)
            requires entry_tests(targets,accept)==entry_tests(prev,accept)+timing::accepted(row,test),
                x==width*entry_tests(prev,accept),a==width*timing::accepted(row,test);
        assert(mass*timing::uniform_after(width,k,accept)==y+b) by(nonlinear_arith)
            requires timing::uniform_after(width,k,accept)==timing::uniform_after(width,index,accept)+timing::votes(width,test),
                y==mass*timing::uniform_after(width,index,accept), b==mass*timing::votes(width,test);
        assert(k*(width-1)*mass==index*(width-1)*mass+(width-1)*mass) by(nonlinear_arith) requires k==index+1;
        assert(x<=y+index*(width-1)*mass && y<=x+index*(width-1)*mass);
        assert(a<=b+(width-1)*mass && b<=a+(width-1)*mass);
    } else {
        assert(entry_tests(targets,accept)==0 && timing::uniform_after(width,k,accept)==0);
        assert(k*(width-1)*mass==0) by(nonlinear_arith) requires k==0;
    }
}
}

verus! {
// Stage the authorized joint bit after the eligibility cutoff but before
// the prearmed padded timer. A grant is a reached host-visible opportunity
// for this notification. A stopped prefix may have no grant. A ready reply
// timestamp includes the complete private read and the range check.
pub open spec fn missed_grant(reply:Option<nat>,grant:Option<nat>)->bool {
    match grant {
        None => false,
        Some(g) => match reply {None=>true,Some(r)=>g<r},
    }
}

// The callback/queue/recipient continuation can see the target itself.
// Charge preparation only on reached grants. Outside the first D ticks it
// suffices to bound missing or late preparation on the actual grant.
pub proof fn staged_query<V>(cut:nat,n:nat,d:nat,reply:spec_fn(nat)->Option<nat>,
    grant:spec_fn(nat)->Option<nat>,actual:spec_fn(nat)->V,cover:spec_fn(nat)->V,
    other:spec_fn(nat)->bool,test:spec_fn(V)->bool)
    requires forall|t:nat| cut<=t<cut+n && !other(t) && !missed_grant(reply(t),grant(t))
        ==> #[trigger] actual(t)==cover(t),
    ensures ({
        let a=|t:nat| test(actual(t));
        let b=|t:nat| test(cover(t));
        let residual=|t:nat| other(t) || (cut+d<=t && missed_grant(reply(t),grant(t)));
        let bound=overrun(cut,n,cut+d)+jitter::line(cut,n,residual);
        &&& jitter::line(cut,n,a)<=jitter::line(cut,n,b)+bound
        &&& jitter::line(cut,n,b)<=jitter::line(cut,n,a)+bound
    }),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        staged_query(cut,k,d,reply,grant,actual,cover,other,test);
        let t=cut+k;
        if !other(t) && !missed_grant(reply(t),grant(t)) {
            assert(actual(t)==cover(t));
        }
    }
}

pub proof fn on_time_reply(target:nat,by:nat,g:nat,r:nat)
    requires by<=target<=g,r<=by,
    ensures !missed_grant(Some(r),Some(g)),
{}
}

verus! {
// Countermodel to deriving a full-game number from eligibility and target
// padding alone. Both arms have the same bit and draw exactly the same target.
// All protected preparation can finish before the target. Only observation
// latency changes. The test sees the public arrival and cutoff alone.
pub proof fn dispatch_countermodel(cut:nat,width:nat,lag:nat,n:nat,target:spec_fn(nat)->nat)
    requires forall|i:nat| i<n ==> cut<=#[trigger] target(i)<cut+width,
    ensures ({
        let accept=|arrival:nat| arrival<cut+width+lag;
        let first=|i:nat| accept(target(i)+lag);
        let second=|i:nat| accept(target(i)+lag+width);
        &&& jitter::line(0,n,first)==n
        &&& jitter::line(0,n,second)==0
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        dispatch_countermodel(cut,width,lag,i,target);
        assert(cut<=target(i)<cut+width);
    }
}
}
