//! Infer an interval for the physical host count between two double PMU sweeps.
use super::{keys,host_work,task,domain,covered,measured,partition,Reading};
use crate::{two_guest_retirement as scope,retired_epoch::{Run,Task}};
#[path="host_sweep_history.rs"]
pub mod history;
use vstd::prelude::*;
verus! {

pub struct Read {pub at:int,pub n:nat}
pub struct Sweep {pub early:Read,pub late:Read}
pub type Samples=spec_fn(Task)->Sweep;
pub struct Bounds {pub low:nat,pub high:nat}

// The tracer chooses one instant after every early read and before any late
// read. Different tasks may run between all of these samples. A never-started
// or completed task can use the cut itself with its known zero or final value.
pub open spec fn surrounds(t:Task,s:Sweep,r:Seq<Run>,cut:int)->bool {
    &&& 0<=s.early.at<=cut<=s.late.at<=r.len()
    &&& s.early.n==task(t,r.take(s.early.at)) && s.late.n==task(t,r.take(s.late.at))
}
pub open spec fn delta(a:Sweep,b:Sweep)->Bounds {
    Bounds{low:if b.early.n>a.late.n {(b.early.n-a.late.n) as nat} else {0},
           high:(b.late.n-a.early.n) as nat}
}
pub open spec fn sum(ts:Seq<Task>,a:Samples,b:Samples)->Bounds decreases ts.len() {
    if ts.len()==0 {Bounds{low:0,high:0}} else {
        let rest=sum(ts.drop_last(),a,b);let x=delta(a(ts.last()),b(ts.last()));
        Bounds{low:rest.low+x.low,high:rest.high+x.high}
    }
}

proof fn difference(t:Task,r:Seq<Run>,i:int,j:int)
    requires 0<=i<=j<=r.len(),
    ensures task(t,r.take(j))==task(t,r.take(i))+task(t,r.subrange(i,j)),
{
    assert(r.take(j) =~= r.take(i)+r.subrange(i,j));
    super::exchange::joined(t,r.take(i),r.subrange(i,j));
}
// A task may report its terminal exit after a cut even when its user-mode
// work is complete. Equality of the early sample and final PMU certifies this.
pub proof fn terminal_at_cut(t:Task,r:Seq<Run>,i:int,s:Sweep)
    requires surrounds(t,s,r,i),s.early.n==task(t,r),
    ensures task(t,r.subrange(i,r.len() as int))==0,
{
    assert(r.take(r.len() as int) =~= r);
    difference(t,r,s.early.at,i);
    difference(t,r,i,r.len() as int);
}
proof fn one(t:Task,r:Seq<Run>,i:int,j:int,a:Sweep,b:Sweep)
    requires 0<=i<=j<=r.len(),surrounds(t,a,r,i),surrounds(t,b,r,j),
    ensures delta(a,b).low<=task(t,r.subrange(i,j))<=delta(a,b).high,
{
    difference(t,r,a.early.at,i);difference(t,r,i,a.late.at);
    difference(t,r,b.early.at,j);difference(t,r,j,b.late.at);
    difference(t,r,i,j);
}
pub open spec fn faithful(ts:Seq<Task>,r:Seq<Run>,i:int,j:int,a:Samples,b:Samples)->bool {
    forall|k:int| 0<=k<ts.len() ==> {
        let t=#[trigger] ts[k];surrounds(t,a(t),r,i) && surrounds(t,b(t),r,j)
    }
}
pub proof fn interval(ts:Seq<Task>,r:Seq<Run>,i:int,j:int,a:Samples,b:Samples)
    requires 0<=i<=j<=r.len(),faithful(ts,r,i,j,a,b),
    ensures sum(ts,a,b).low<=host_work(ts,r.subrange(i,j))<=sum(ts,a,b).high,
    decreases ts.len(),
{
    if ts.len()>0 {
        let pre=ts.drop_last();let t=ts.last();
        assert forall|k:int| 0<=k<pre.len() implies #[trigger] pre[k]==ts[k] by {}
        assert(ts[ts.len()-1]==t);
        interval(pre,r,i,j,a,b);one(t,r,i,j,a(t),b(t));
    }
}
pub proof fn physical(d:scope::Domains,h:scope::HostTree,terminal:Seq<Reading>,r:Seq<Run>,
    i:int,j:int,a:Samples,b:Samples)
    requires 0<=i<=j<=r.len(),scope::separated(d),measured(terminal,d,h),
        covered(d,h,keys(terminal),r.subrange(i,j)),faithful(keys(terminal),r,i,j,a,b),
    ensures ({
        let x=r.subrange(i,j);let g=domain(d.service,x)+domain(d.recipient,x);
        let bounds=sum(keys(terminal),a,b);let count=scope::physical(d,h,x);
        &&& count.is_some()
        &&& g+bounds.low<=count.unwrap()<=g+bounds.high
        &&& bounds.low==bounds.high ==> count.unwrap()==g+bounds.low
    }),
{
    interval(keys(terminal),r,i,j,a,b);
    partition(d,h,terminal,r.subrange(i,j));
}

pub struct Capture {
    pub d:scope::Domains,pub h:scope::HostTree,pub terminal:Seq<Reading>,pub runs:Seq<Run>,
    pub begin:int,pub end:int,pub open:Samples,pub close:Samples,
}
pub open spec fn valid(c:Capture)->bool {
    &&& 0<=c.begin<=c.end<=c.runs.len() && scope::separated(c.d) && measured(c.terminal,c.d,c.h)
    &&& covered(c.d,c.h,keys(c.terminal),c.runs.subrange(c.begin,c.end))
    &&& faithful(keys(c.terminal),c.runs,c.begin,c.end,c.open,c.close)
}
pub open spec fn host_bounds(c:Capture)->Bounds {sum(keys(c.terminal),c.open,c.close)}
pub open spec fn guests(c:Capture)->nat {
    let x=c.runs.subrange(c.begin,c.end);
    domain(c.d.service,x)+domain(c.d.recipient,x)
}
pub open spec fn total(c:Capture)->Option<nat> {
    scope::physical(c.d,c.h,c.runs.subrange(c.begin,c.end))
}
// Counts cover the same scopes within each arm, even when the two runs have
// different task identities and numbers of lifetimes.
pub proof fn paired(a:Capture,b:Capture)
    requires valid(a),valid(b),
    ensures ({
        let ha=host_bounds(a);let hb=host_bounds(b);
        let dg=guests(b) as int-guests(a) as int;
        let dt=total(b).unwrap() as int-total(a).unwrap() as int;
        &&& total(a).is_some() && total(b).is_some()
        &&& dg+hb.low as int-ha.high as int<=dt<=dg+hb.high as int-ha.low as int
        &&& dt==0 ==> ha.low as int-hb.high as int<=dg<=ha.high as int-hb.low as int
        &&& guests(a)==guests(b) && (ha.high<hb.low || hb.high<ha.low) ==> dt!=0
    }),
{
    physical(a.d,a.h,a.terminal,a.runs,a.begin,a.end,a.open,a.close);
    physical(b.d,b.h,b.terminal,b.runs,b.begin,b.end,b.open,b.close);
}
}
