//! A sampled nonzero response charges a completed generator on the service worker.
use super::{service,Route,FLOOR};
use super::super::{domain,task,guest_floor as guest,sweeps,Reading,keys};
use crate::{retired_epoch::{self as epoch,Component,Capture,Registry,Run,Task},
    service_supervisor as slot,worker_instruction_count as worker,sidecar_instruction_count as gate,
    two_guest_retirement as scope,instruction_count_game::callback as cb};
use vstd::prelude::*;
verus! {
// From the original generate RET target through the sixteenth Slot byte store.
pub const INSTALL:u64=149;
pub const GENERATE:u64=2_015_148_178_841;
pub open spec fn parts(reg:Registry,r:Seq<Run>)->nat {
    epoch::amount(reg,r,Some(Component::Worker))+epoch::amount(reg,r,Some(Component::Generate))
    +epoch::amount(reg,r,Some(Component::Step))+epoch::amount(reg,r,Some(Component::Reset))
}
// The transport runs on another service task; the two accounting categories cannot overlap.
proof fn disjoint(reg:Registry,r:Seq<Run>,t:Task,id:nat,inv:epoch::Invocation)
    requires t.domain==id,inv.task.domain==id,inv.task!=t,
        forall|i:int| 0<=i<r.len() && epoch::included(reg,#[trigger] r[i]) && epoch::in_worker(r[i].component)
            ==> r[i].task==inv.task,
    ensures task(t,r)+parts(reg,r)<=domain(id,r),
    decreases r.len(),
{
    if r.len()>0 {
        let pre=r.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]==r[i] by {}
        disjoint(reg,pre,t,id,inv);
        let x=r.last();
        assert(x==r[r.len()-1]);
        if epoch::included(reg,x) && epoch::in_worker(x.component) {assert(x.task==inv.task);}
    }
}
// A hit's installed-slot cut is physically in the captured invocation. Cancellation
// has its own charged body, while the 149 fixed instructions include the ID wipe and codec.
pub open spec fn sampled(profile:gate::Profile,reg:Registry,v:Capture,t:Task,s:slot::State,body:Seq<u8>)->bool {
    let w=v.cut.worker;let c=w.control;let call=worker::call_position(c);
    &&& slot::valid(s)
    &&& body==if s.slot.ready {s.slot.body.unwrap()} else {slot::sentinel()}
    &&& epoch::matches_windows(profile,reg,v) && v.worker_scope.is_some()
    &&& v.worker_scope.unwrap().task.domain==t.domain && v.worker_scope.unwrap().task!=t
    &&& s.slot.ready ==> worker::calls_generate(c)
        && worker::offset(c,w.begin)<call
        && call+INSTALL+worker::cancellation(c.cancel)<=worker::offset(c,w.end)
}
pub proof fn measured(profile:gate::Profile,reg:Registry,v:Capture,q:Route,last:int,s:slot::State,body:Seq<u8>)
    requires sampled(profile,reg,v,q.t,s,body),super::qualified(v.runs,q.t.domain,last,q),
    ensures FLOOR as nat+(if body!=slot::sentinel() {GENERATE as nat+INSTALL as nat} else {0nat})
        <=domain(q.t.domain,v.runs),
{
    service(v.runs,q.t.domain,last,q);
    if body!=slot::sentinel() {
        epoch::scoped_worker(profile,reg,v);
        let w=v.cut.worker;
        assert(worker::offset(w.control,w.end)>=worker::offset(w.control,w.begin)+INSTALL);
        assert(epoch::amount(reg,v.runs,Some(Component::Worker))==worker::count(w));
        disjoint(reg,v.runs,q.t,q.t.domain,v.worker_scope.unwrap());
    }
}
// The published body can be the zero deadline sentinel even if the evaluator
// finishes later. A trace through the joined worker return prices its full
// invocation independently of the earlier sample.
pub proof fn after_join(profile:gate::Profile,reg:Registry,v:Capture,q:Route,last:int)
    requires epoch::matches_windows(profile,reg,v),v.worker_scope.is_some(),
        v.worker_scope.unwrap().task.domain==q.t.domain,v.worker_scope.unwrap().task!=q.t,
        v.cut.worker.begin==0,v.cut.worker.end==worker::total(v.cut.worker.control),
        super::qualified(v.runs,q.t.domain,last,q),
    ensures ({
        let c=v.cut.worker.control;let model=if worker::calls_generate(c) {GENERATE as nat} else {0};
        &&& parts(reg,v.runs)==worker::total(c)+model
        &&& FLOOR as nat+worker::total(c)+model<=domain(q.t.domain,v.runs)
    }),
{
    let w=v.cut.worker;let g=v.cut.service;let s=v.cut.step;
    epoch::scoped_worker(profile,reg,v);
    worker::complete_invocation(w.control,g,s);
    crate::generate_instruction_count::split_children(g,s);
    service(v.runs,q.t.domain,last,q);
    disjoint(reg,v.runs,q.t,q.t.domain,v.worker_scope.unwrap());
}
pub proof fn physical(d:scope::Domains,h:scope::HostTree,terminal:Seq<Reading>,r:Seq<Run>,
    i:int,j:int,a:sweeps::Samples,b:sweeps::Samples,c:guest::CutOrder,p:Task,ch:Task,
    v:Seq<guest::Iteration>,f:cb::Fixture,q:Route,profile:gate::Profile,reg:Registry,cap:Capture,
    s:slot::State,body:Seq<u8>)
    requires 0<=i<=j<=r.len(),scope::separated(d),super::super::measured(terminal,d,h),
        super::super::covered(d,h,keys(terminal),r.subrange(i,j)),sweeps::faithful(keys(terminal),r,i,j,a,b),
        guest::qualified(r.subrange(i,j),c,d.recipient,p,ch,v,f),
        super::qualified(r.subrange(i,j),d.service,c.handler_entry,q),c.selector_sent<=q.open_call,
        cap.runs==r.subrange(i,j),sampled(profile,reg,cap,q.t,s,body),
    ensures scope::physical(d,h,r.subrange(i,j)).is_some(),
        sweeps::sum(keys(terminal),a,b).low+guest::floor(f)+FLOOR as nat+
            (if body!=slot::sentinel() {GENERATE as nat+INSTALL as nat} else {0nat})
        <=scope::physical(d,h,r.subrange(i,j)).unwrap(),
{
    guest::physical(d,h,terminal,r,i,j,a,b,c,p,ch,v,f);
    measured(profile,reg,cap,q,c.handler_entry,s,body);
}
}
