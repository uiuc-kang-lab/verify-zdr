//! Terminal sums for independent, pinned, user-only PMU counters opened
//! at each traced task's initial stop and closed at its kernel exit event.
use crate::{instruction_count_game as game,retired_epoch as epoch,two_guest_retirement as scope};
#[path="receipt_wire_bounds.rs"]
pub mod receipt_wire;
#[path="joined_physical_receipt.rs"]
pub mod joined;
#[path="joined_wire_stops.rs"]
pub mod wire_stops;
#[path="joined_stopped_retirement.rs"]
pub mod stopped;
#[path="host_exchange_window.rs"]
pub mod exchange;
#[path="private_fixed_relay.rs"]
pub mod submission;
#[path="host_sweep_bounds.rs"]
pub mod sweeps;
#[path="guest_exchange_floor.rs"]
pub mod guest_floor;
#[path="service_exchange_floor.rs"]
pub mod service_floor;
use vstd::prelude::*;
verus! {
pub struct Reading {pub task:epoch::Task,pub retired:u64,pub enabled:u64,pub running:u64}
pub open spec fn keys(samples:Seq<Reading>)->Seq<epoch::Task> {
    samples.map(|_:int,s:Reading| s.task)
}
pub open spec fn sum(samples:Seq<Reading>)->nat decreases samples.len() {
    if samples.len()==0 {0} else {sum(samples.drop_last())+samples.last().retired as nat}
}
pub open spec fn measured(samples:Seq<Reading>,d:scope::Domains,h:scope::HostTree)->bool {
    &&& keys(samples).no_duplicates()
    &&& forall|i:int| 0<=i<samples.len() ==> {
        let s=#[trigger] samples[i];
        &&& s.task.domain==d.host && scope::host_member(d.host,h,s.task)==Some(true)
        &&& s.enabled>0 && s.enabled==s.running
    }
}
pub open spec fn task(t:epoch::Task,r:Seq<epoch::Run>)->nat decreases r.len() {
    if r.len()==0 {0} else {let x=r.last();
        task(t,r.drop_last())+if x.user_mode && x.task==t {x.n} else {0}}
}
pub open spec fn domain(id:nat,r:Seq<epoch::Run>)->nat decreases r.len() {
    if r.len()==0 {0} else {let x=r.last();
        domain(id,r.drop_last())+if x.user_mode && x.task.domain==id {x.n} else {0}}
}
pub open spec fn host_work(ts:Seq<epoch::Task>,r:Seq<epoch::Run>)->nat decreases ts.len() {
    if ts.len()==0 {0} else {host_work(ts.drop_last(),r)+task(ts.last(),r)}
}
proof fn append(ts:Seq<epoch::Task>,r:Seq<epoch::Run>,x:epoch::Run)
    requires ts.no_duplicates(),
    ensures host_work(ts,r.push(x))==host_work(ts,r)+if x.user_mode && ts.contains(x.task) {x.n} else {0},
    decreases ts.len(),
{
    assert(r.push(x).drop_last() =~= r);
    if ts.len()>0 {
        let pre=ts.drop_last();
        assert(pre.no_duplicates());
        assert(!pre.contains(ts.last())) by {
            if pre.contains(ts.last()) {
                let i=pre.index_of(ts.last());
                assert(ts[i]==ts[ts.len()-1]);
            }
        }
        append(pre,r,x);
        assert(ts =~= pre.push(ts.last()));
    }
}
pub open spec fn covered(d:scope::Domains,h:scope::HostTree,ts:Seq<epoch::Task>,r:Seq<epoch::Run>)->bool {
    &&& scope::resolved(d,h,r)
    &&& forall|i:int| 0<=i<r.len() && (#[trigger] r[i]).user_mode && r[i].task.domain==d.host
        && scope::member(d,h,r[i].task)==Some(true) ==> ts.contains(r[i].task)
}
pub(crate) proof fn partition(d:scope::Domains,h:scope::HostTree,s:Seq<Reading>,r:Seq<epoch::Run>)
    requires scope::separated(d),measured(s,d,h),covered(d,h,keys(s),r),
    ensures scope::physical(d,h,r)==Some(domain(d.service,r)+domain(d.recipient,r)+host_work(keys(s),r)),
    decreases r.len(),
{
    if r.len()>0 {
        let pre=r.drop_last();
        let x=r.last();
        assert forall|i:int| 0<=i<pre.len() implies (#[trigger] pre[i])==r[i] by {}
        partition(d,h,s,pre);
        append(keys(s),pre,x);
        assert(pre.push(x) =~= r);
        if keys(s).contains(x.task) {
            let i=keys(s).index_of(x.task);
            assert(s[i].task==x.task);
            assert(s[i].task.domain==d.host && scope::host_member(d.host,h,s[i].task)==Some(true));
        }
        assert(r[r.len()-1]==x);
        if x.user_mode {
            assert(scope::member(d,h,x.task).is_some());
            if x.task.domain==d.host && scope::member(d,h,x.task)==Some(true) {
                assert(keys(s).contains(r[r.len()-1].task));
            }
        }
        assert(host_work(keys(s),r)==host_work(keys(s),pre)+
            if x.user_mode && keys(s).contains(x.task) {x.n} else {0});
        let p=domain(d.service,pre)+domain(d.recipient,pre)+host_work(keys(s),pre);
        assert(scope::physical(d,h,pre)==Some(p));
        let a=if x.user_mode && x.task.domain==d.service {x.n} else {0nat};
        let b=if x.user_mode && x.task.domain==d.recipient {x.n} else {0nat};
        let c=if x.user_mode && keys(s).contains(x.task) {x.n} else {0nat};
        assert(domain(d.service,r)==domain(d.service,pre)+a);
        assert(domain(d.recipient,r)==domain(d.recipient,pre)+b);
        assert(scope::physical(d,h,r)==Some(p+a+b+c)) by {
            reveal_with_fuel(scope::physical,2);
            if !x.user_mode {} else if x.task.domain==d.service {} else if x.task.domain==d.recipient {}
            else if x.task.domain==d.host {if keys(s).contains(x.task) {}}
        }
    } else {
        assert(r =~= Seq::<epoch::Run>::empty());
        empty(keys(s));
    }
}
proof fn empty(ts:Seq<epoch::Task>)
    ensures host_work(ts,Seq::empty())==0,
    decreases ts.len(),
{
    if ts.len()>0 {empty(ts.drop_last());}
}
pub open spec fn faithful(s:Seq<Reading>,r:Seq<epoch::Run>)->bool {
    forall|i:int| 0<=i<s.len() ==> (#[trigger] s[i]).retired as nat==task(s[i].task,r)
}
proof fn subtotal(s:Seq<Reading>,r:Seq<epoch::Run>)
    requires faithful(s,r),
    ensures sum(s)==host_work(keys(s),r),
    decreases s.len(),
{
    if s.len()>0 {
        let pre=s.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies (#[trigger] pre[i])==s[i] by {}
        assert(keys(pre) =~= keys(s).drop_last());
        assert(keys(s).last()==s.last().task);
        subtotal(pre,r);
    }
}
pub proof fn terminal(d:scope::Domains,h:scope::HostTree,s:Seq<Reading>,r:Seq<epoch::Run>)
    requires scope::separated(d),measured(s,d,h),covered(d,h,keys(s),r),faithful(s,r),
    ensures scope::physical(d,h,r)==Some(sum(s)+domain(d.service,r)+domain(d.recipient,r)),
{
    partition(d,h,s,r);
    subtotal(s,r);
}
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,d:scope::Domains,h:scope::HostTree,
    role:spec_fn(epoch::Task)->scope::GuestRole,src:epoch::Source<M,R,A,T>,s:game::State<M,R>,
    u:game::Request,a:A,c:(bool,T),samples:Seq<Reading>)
    requires scope::separated(d),measured(samples,d,h),
    ensures ({
        let reg=scope::registry(d,h,role);
        let plan=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let v=src(s,u,a,c,plan);
        let x=game::native(epoch::model(z,reg,src))(s,u,a,c);
        covered(d,h,keys(samples),v.runs) && faithful(samples,v.runs)
            && epoch::matches_windows(z.profile,reg,v)
            ==> x.1.0.0==s.0.core.machine.1+sum(samples)+domain(d.service,v.runs)+domain(d.recipient,v.runs)
    }),
{
    let plan=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
    let v=src(s,u,a,c,plan);
    if covered(d,h,keys(samples),v.runs) && faithful(samples,v.runs) {
        terminal(d,h,samples,v.runs);
        scope::observed(z,d,h,role,src,s,u,a,c);
    }
}

}
