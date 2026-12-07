//! Instruction debits for the whole ordinary 262-step service generation.
use super::{ep,worker,gen,scope,pmu,sweeps,generator};
use crate::retirement_budget as budget;
use vstd::prelude::*;
verus! {
pub const FULL:u64=2_015_148_178_841;
pub struct Provider { pub d:scope::Domains,pub h:scope::HostTree,pub inv:ep::Invocation }
pub open spec fn only(t:ep::Task)->ep::Registry {
    |q:ep::Task| if t==q {ep::Role::Service} else {ep::Role::External}
}
// A task grant applies only on the generation callee's dynamic interval. It
// may be interrupted by arbitrary other tasks. On-thread work must belong to
// this invocation, including its decoder and resets, through its final RET.
pub open spec fn closed(p:Provider,r:Seq<ep::Run>)->bool {
    &&& scope::separated(p.d) && p.inv.task.domain==p.d.service && scope::resolved(p.d,p.h,r)
    &&& forall|i:int| 0<=i<r.len() && (#[trigger] r[i]).user_mode && r[i].task==p.inv.task
        ==> r[i].worker_invocation==Some(p.inv.number) && generator(r[i].component)
}
pub open spec fn funded(p:Provider,r:Seq<ep::Run>,at:nat,q:nat)->bool {
    at<=FULL && budget::checked(only(p.inv.task),budget::decoder_roster(p.inv.task),
        seq![(FULL-at) as nat],q,r)
}
// Count every other included task directly, in either guest and on the host.
// Counters are not required to line up task IDs between the two executions.
pub open spec fn other(p:Provider,r:Seq<ep::Run>)->nat decreases r.len() {
    if r.len()==0 {0} else {let x=r.last();other(p,r.drop_last())+
        if x.task!=p.inv.task && x.user_mode && scope::member(p.d,p.h,x.task)==Some(true) {x.n} else {0}}
}
pub(crate) proof fn split(p:Provider,r:Seq<ep::Run>)
    requires closed(p,r),
    ensures scope::physical(p.d,p.h,r)==Some(other(p,r)+pmu::task(p.inv.task,r)),
        ep::amount(only(p.inv.task),r,None)==pmu::task(p.inv.task,r),
        super::sub(only(p.inv.task),r)==pmu::task(p.inv.task,r),
    decreases r.len(),
{
    if r.len()>0 {
        let pre=r.drop_last();assert forall|i:int| 0<=i<pre.len() implies (#[trigger] pre[i])==r[i] by {}
        split(p,pre);let x=r.last();assert(x==r[r.len()-1]);
    }
}
pub proof fn capacity()
    ensures worker::child_full()==FULL,
        gen::count(gen::whole())+gen::steps(gen::whole(),gen::StepOffsets{begin:0,end:0})==FULL,
{
    worker::child_extents();
    gen::nested_counts(gen::whole(),gen::StepOffsets{begin:0,end:0},gen::whole().begin,0);
}
pub open spec fn debit(at:nat,q:nat)->nat {budget::allowance(q,(FULL-at) as nat)}
pub proof fn cut(p:Provider,r:Seq<ep::Run>,at:nat,q:nat)
    requires closed(p,r),funded(p,r,at,q),
    ensures scope::physical(p.d,p.h,r)==Some(other(p,r)+debit(at,q)),
        super::sub(only(p.inv.task),r)==debit(at,q),at+debit(at,q)<=FULL,
{
    capacity();let t=p.inv.task;let roster=budget::decoder_roster(t);let cap=seq![(FULL-at) as nat];
    assert(budget::canonical(roster,cap));budget::quantum(only(t),roster,cap,q,r);
    reveal_with_fuel(budget::available,2);split(p,r);
}
// If a legacy native cursor window is also recorded, its endpoint is forced
// by the grant and its opening ordinality. No equality of endpoint cursors.
pub proof fn cursor(p:Provider,v:ep::Capture,at:nat,q:nat)
    requires closed(p,v.runs),funded(p,v.runs,at,q),v.worker_scope==Some(p.inv),
        super::measured(only(p.inv.task),v),
        at==worker::child_position(v.cut.service.begin,v.cut.step.begin),
    ensures worker::child_position(v.cut.service.end,v.cut.step.end)==at+debit(at,q),
{
    cut(p,v.runs,at,q);gen::split_children(v.cut.service,v.cut.step);
    worker::projected_window(v.cut.worker,v.cut.service,v.cut.step);
}
pub open spec fn step(r:nat)->gen::Cursor {gen::Cursor::Round(r,gen::Phase::StepCall,gen::STEP_CALL as nat)}
pub open spec fn start(r:nat)->nat {worker::child_position(step(r),0)}
proof fn separated_steps(r:nat,s:nat)
    requires r<s<gen::ROUNDS,
    ensures start(r)+gen::step_span(r)<start(s),
    decreases s-r,
{
    gen::next_step(r);
    assert(gen::span(gen::ROUNDS as nat)==5925552) by(compute_only);
    assert(start(r)+gen::step_span(r)<start(r+1));
    if r+1<s {separated_steps(r+1,s);}
}
// From the common debit, an interior decoder cut has a unique round and
// instruction offset. This leaves individual Decoder::step PC/addresses opaque.
pub proof fn decoder_ordinal(r:nat,i:nat,s:nat,j:nat,ordinal:nat)
    requires r<gen::ROUNDS && s<gen::ROUNDS,i<=gen::step_span(r),j<=gen::step_span(s),
        worker::child_position(step(r),i)==ordinal,worker::child_position(step(s),j)==ordinal,
    ensures r==s && i==j,
{
    if r<s {separated_steps(r,s);} else if s<r {separated_steps(s,r);}
}
pub open spec fn priced(p:Provider,v:ep::Capture,at:nat,q:nat)->bool {
    closed(p,v.runs) && funded(p,v.runs,at,q) && v.worker_scope==Some(p.inv)
        && super::measured(only(p.inv.task),v) && at==worker::child_position(v.cut.service.begin,v.cut.step.begin)
}
pub proof fn paired_decoders(a:Provider,x:ep::Capture,r:nat,b:Provider,y:ep::Capture,s:nat,at:nat,q:nat)
    requires priced(a,x,at,q),priced(b,y,at,q),x.cut.service.end==step(r),y.cut.service.end==step(s),
    ensures r==s,x.cut.step.end==y.cut.step.end,
{
    cursor(a,x,at,q);cursor(b,y,at,q);
    decoder_ordinal(r,x.cut.step.end,s,y.cut.step.end,at+debit(at,q));
}
// Optional host PMU certificate for the remaining aggregate; works when
// exact host endpoints are unavailable. Both guest residual terms are explicit.
pub proof fn bounded(p:Provider,c:sweeps::Capture,at:nat,q:nat)
    requires c.d==p.d,c.h==p.h,sweeps::valid(c),
        closed(p,c.runs.subrange(c.begin,c.end)),funded(p,c.runs.subrange(c.begin,c.end),at,q),
    ensures ({
        let r=c.runs.subrange(c.begin,c.end);let host=sweeps::host_bounds(c);
        let rest=super::other(p.d.service,p.inv,r)+pmu::domain(p.d.recipient,r);
        &&& sweeps::total(c).is_some()
        &&& host.low+rest+debit(at,q)<=sweeps::total(c).unwrap()<=host.high+rest+debit(at,q)
    }),
{
    let r=c.runs.subrange(c.begin,c.end);cut(p,r,at,q);split(p,r);guest_split(p,r);
    sweeps::physical(c.d,c.h,c.terminal,c.runs,c.begin,c.end,c.open,c.close);
}
proof fn guest_split(p:Provider,r:Seq<ep::Run>)
    requires closed(p,r),
    ensures pmu::domain(p.d.service,r)==super::other(p.d.service,p.inv,r)+pmu::task(p.inv.task,r),
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();assert forall|i:int| 0<=i<a.len() implies (#[trigger] a[i])==r[i] by {}
        guest_split(p,a);assert(r.last()==r[r.len()-1]);
    }
}

// Return from generation ends this contract. Work past RET belongs to a
// subsequent phase even when the last grant had unused credit.
pub type History=Seq<nat>;
pub type Grants=spec_fn(History)->Option<nat>;
pub type Residual=spec_fn(History)->nat;
pub open spec fn next(h:History,n:nat)->History {h.push((if h.len()==0 {0nat} else {h.last()})+n)}
pub open spec fn actual(p:Provider,windows:Seq<Seq<ep::Run>>,h:History)->History decreases windows.len() {
    if windows.len()==0 {h} else {actual(p,windows.skip(1),next(h,scope::physical(p.d,p.h,windows.first()).unwrap()))}
}
pub open spec fn legal(p:Provider,windows:Seq<Seq<ep::Run>>,at:nat,h:History,g:Grants,res:Residual,fuel:nat)->bool
    decreases fuel,
{
    if fuel==0 || at==FULL || g(h).is_none() {windows.len()==0}
    else if windows.len()==0 {false} else {
        let r=windows.first();let q=g(h).unwrap();
        &&& closed(p,r) && funded(p,r,at,q) && other(p,r)==res(h)
        &&& legal(p,windows.skip(1),at+pmu::task(p.inv.task,r),next(h,scope::physical(p.d,p.h,r).unwrap()),
            g,res,(fuel-1) as nat)
    }
}
pub proof fn adaptive(a:Provider,ra:Seq<Seq<ep::Run>>,b:Provider,rb:Seq<Seq<ep::Run>>,
    at:nat,h:History,g:Grants,res:Residual,fuel:nat)
    requires at<=FULL,legal(a,ra,at,h,g,res,fuel),legal(b,rb,at,h,g,res,fuel),
    ensures actual(a,ra,h)==actual(b,rb,h),
    decreases fuel,
{
    if fuel>0 && at<FULL && g(h).is_some() {
        let x=ra.first();let y=rb.first();let q=g(h).unwrap();
        cut(a,x,at,q);cut(b,y,at,q);split(a,x);split(b,y);
        adaptive(a,ra.skip(1),b,rb.skip(1),at+debit(at,q),next(h,other(a,x)+debit(at,q)),g,res,(fuel-1) as nat);
    }
}
}
