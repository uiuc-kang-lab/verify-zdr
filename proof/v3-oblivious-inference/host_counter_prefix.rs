//! Bounds between user-mode task-start and terminal counter readings.
//! Active tasks may execute concurrently between two collector events.
use crate::host_counter_partition as count;
use crate::retired_epoch::{Task,Run};
use vstd::prelude::*;
verus! {
pub enum Phase {NotStarted,Active,Stopped}
pub type Stages=spec_fn(Task)->Phase;
pub type Progress=spec_fn(Task)->nat;
pub open spec fn low(s:Seq<count::Reading>,p:Stages)->nat decreases s.len() {
    if s.len()==0 {0} else {
        let x=s.last();
        low(s.drop_last(),p)+if p(x.task) is Stopped {x.retired as nat} else {0}
    }
}
pub open spec fn high(s:Seq<count::Reading>,p:Stages)->nat decreases s.len() {
    if s.len()==0 {0} else {
        let x=s.last();
        high(s.drop_last(),p)+if p(x.task) is NotStarted {0} else {x.retired as nat}
    }
}
pub open spec fn live(s:Seq<count::Reading>,p:Stages)->nat decreases s.len() {
    if s.len()==0 {0} else {
        let x=s.last();
        live(s.drop_last(),p)+if p(x.task) is Active {x.retired as nat} else {0}
    }
}
pub open spec fn subtotal(s:Seq<count::Reading>,a:Progress)->nat decreases s.len() {
    if s.len()==0 {0} else {subtotal(s.drop_last(),a)+a(s.last().task)}
}
pub open spec fn cut(s:Seq<count::Reading>,p:Stages,a:Progress)->bool {
    forall|i:int| 0<=i<s.len() ==> {
        let x=#[trigger] s[i];
        let value=a(x.task);
        match p(x.task) {
            Phase::NotStarted=>value==0,Phase::Stopped=>value==x.retired,
            Phase::Active=>a(x.task)<=x.retired,
        }
    }
}
pub proof fn envelope(s:Seq<count::Reading>,p:Stages,a:Progress)
    requires cut(s,p,a),
    ensures low(s,p)<=subtotal(s,a)<=high(s,p)<=count::sum(s), high(s,p)==low(s,p)+live(s,p),
        live(s,p)==0 ==> subtotal(s,a)==low(s,p),
    decreases s.len(),
{
    if s.len()>0 {
        let pre=s.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies (#[trigger] pre[i])==s[i] by {}
        envelope(pre,p,a);
        assert(s[s.len()-1]==s.last());
        match p(s.last().task) {Phase::Active=>{},Phase::NotStarted=>{},Phase::Stopped=>{}}
    }
}
proof fn task_join(t:Task,a:Seq<Run>,b:Seq<Run>)
    ensures count::task(t,a+b)==count::task(t,a)+count::task(t,b),
    decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);} else {
        assert((a+b).drop_last() =~= a+b.drop_last());
        task_join(t,a,b.drop_last());
    }
}
pub open spec fn absent(t:Task,r:Seq<Run>)->bool {
    forall|j:int| 0<=j<r.len() && (#[trigger] r[j]).user_mode ==> r[j].task!=t
}
proof fn idle(t:Task,r:Seq<Run>)
    requires absent(t,r),
    ensures count::task(t,r)==0,
    decreases r.len(),
{
    if r.len()>0 {
        let pre=r.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies (#[trigger] pre[i])==r[i] by {}
        assert(r[r.len()-1]==r.last());
        idle(t,pre);
    }
}
// The two event boundaries are facts about the tracing protocol. Between
// them a live task may retire any prefix, independently of the other tasks.
pub proof fn native_cut(s:Seq<count::Reading>,p:Stages,before:Seq<Run>,after:Seq<Run>)
    requires count::faithful(s,before+after),
        forall|i:int| 0<=i<s.len() ==> {
            let t=(#[trigger] s[i]).task;
            &&& p(t) is NotStarted ==> absent(t,before)
            &&& p(t) is Stopped ==> absent(t,after)
        },
    ensures ({
        let n=subtotal(s,|t:Task| count::task(t,before));
        &&& low(s,p)<=n<=high(s,p)
        &&& high(s,p)-low(s,p)==live(s,p)
    }),
{
    let a=|t:Task| count::task(t,before);
    assert forall|i:int| 0<=i<s.len() implies ({
        let x=#[trigger] s[i];
        match p(x.task) {
            Phase::NotStarted=>a(x.task)==0,Phase::Stopped=>a(x.task)==x.retired,
            Phase::Active=>a(x.task)<=x.retired,
        }
    }) by {
        let t=s[i].task;
        task_join(t,before,after);
        match p(t) {Phase::NotStarted=>idle(t,before),Phase::Stopped=>idle(t,after),Phase::Active=>{}}
    }
    envelope(s,p,a);
}

// A task family is identified by lifetime, so reused numeric TIDs stay distinct.
pub type Family=spec_fn(Task)->bool;
pub open spec fn family_at(f:Family,r:Seq<Run>,n:nat)->nat decreases n {
    if n==0 || n>r.len() {0} else {
        let x=r[n-1];
        family_at(f,r,(n-1) as nat)+if x.user_mode && f(x.task) {x.n} else {0}
    }
}
proof fn family_mono(f:Family,r:Seq<Run>,a:nat,b:nat)
    requires a<=b<=r.len(),
    ensures family_at(f,r,a)<=family_at(f,r,b),
    decreases b-a,
{
    if a<b {family_mono(f,r,a,(b-1) as nat);}
}
pub(crate) proof fn union_at(f:Family,g:Family,r:Seq<Run>,n:nat)
    requires n<=r.len(),forall|t:Task| !(#[trigger] f(t) && g(t)),
    ensures family_at(|t:Task| f(t)||g(t),r,n)==family_at(f,r,n)+family_at(g,r,n),
    decreases n,
{
    if n>0 {
        union_at(f,g,r,(n-1) as nat);
        let t=r[n-1].task;
        assert(!(f(t)&&g(t)));
    }
}
// The opening and signed receipt can fall anywhere within their respective reads.
// The caller readings can themselves be bounds on a non-atomic inherited PMU read.
pub proof fn detached_receipt(launcher:Family,caller:Family,r:Seq<Run>,
    early_open:nat,open:nat,late_open:nat,early_receipt:nat,receipt:nat,late_receipt:nat,
    open_low:nat,open_high:nat,receipt_low:nat,receipt_high:nat,launcher_low:nat,launcher_high:nat)
    requires forall|t:Task| !(#[trigger] launcher(t) && caller(t)),
        early_open<=open<=late_open<=early_receipt<=receipt<=late_receipt<=r.len(),
        open_low<=family_at(caller,r,early_open),family_at(caller,r,late_open)<=open_high,
        receipt_low<=family_at(caller,r,early_receipt),family_at(caller,r,late_receipt)<=receipt_high,
        launcher_low<=family_at(launcher,r,receipt)-family_at(launcher,r,open)<=launcher_high,
    ensures ({
        let both=|t:Task| launcher(t)||caller(t);
        let work=family_at(both,r,receipt)-family_at(both,r,open);
        launcher_low+receipt_low-open_high<=work<=launcher_high+receipt_high-open_low
    }),
{
    family_mono(caller,r,early_open,open);
    family_mono(caller,r,open,late_open);
    family_mono(caller,r,early_receipt,receipt);
    family_mono(caller,r,receipt,late_receipt);
    union_at(launcher,caller,r,open);
    union_at(launcher,caller,r,receipt);
}
// Even a faithful terminal reading of two user runs does not determine their first prefix.
pub proof fn terminal_ambiguous(x:Run,y:Run)
    requires x.user_mode && y.user_mode && x.task!=y.task && x.n>0,
    ensures ({
        let caller=|t:Task| t==x.task;
        &&& family_at(caller,seq![x,y],2)==family_at(caller,seq![y,x],2)
        &&& family_at(caller,seq![x,y],1)>family_at(caller,seq![y,x],1)
    }),
{
    reveal_with_fuel(family_at,3);
}
}
