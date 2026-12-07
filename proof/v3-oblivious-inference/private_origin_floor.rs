//! The private ingress uses one measured slot callback for every accepted response.
use super::super::{domain,task,service_floor as service};
use crate::{retired_epoch::{self as ep,checkpoint as ck,Task,Run},two_guest_retirement as scope};
use ck::birth::{self,Trace};
#[path="private_origin_pcs.rs"]
pub mod table;
#[path="private_notice_window.rs"]
pub mod notice;
use vstd::prelude::*;
verus! {
pub const FLOOR:u64=34953;
pub open spec fn registry(t:Task)->ep::Registry {
    |a:Task|if a==t {ep::Role::Recipient} else {ep::Role::External}
}
pub open spec fn path(x:Trace,t:Task)->Seq<u64> {
    birth::selected(registry(t),x,t)
}
proof fn measured(x:Trace,t:Task)
    requires birth::checked(registry(t),x,t,t),
    ensures path(x,t).len()==task(t,x.runs),
    decreases x.runs.len(),
{
    if x.runs.len()>0 {
        let prev=Trace{runs:x.runs.drop_last(),pcs:x.pcs.drop_last()};
        assert forall|i:int| 0<=i<prev.runs.len() implies
            (#[trigger] prev.runs[i])==x.runs[i] && prev.pcs[i]==x.pcs[i] by {}
        assert(x.runs.last()==x.runs[x.runs.len()-1]);
        assert(x.pcs.last()==x.pcs[x.runs.len()-1]);
        measured(prev,t);
    }
}
pub open spec fn accepted(callback:Trace,h:Task,wipe:Trace,p:Task)->bool {
    &&& birth::checked(registry(h),callback,h,h) && birth::checked(registry(p),wipe,p,p)
    &&& ck::visit_order(|pc|table::callback(pc),27784,path(callback,h))
    &&& ck::visit_order(|pc|table::wipe(pc),7169,path(wipe,p))
}
pub proof fn cuts(callback:Trace,h:Task,wipe:Trace,p:Task)
    requires accepted(callback,h,wipe,p),
    ensures ({
        let c=path(callback,h);let w=path(wipe,p);
        &&& task(h,callback.runs)==c.len() && task(p,wipe.runs)==w.len()
        &&& c.len()<=27784 && w.len()<=7169
        &&& c.len()>0 && c.last()==0x1b44de ==> c.len()==27764
        &&& c.len()>0 && c.last()==0x1aad69 ==> c.len()==27784
        &&& w.len()>0 && w.last()==0x1ade1c ==> w.len()==1+8*ck::visits(w,0x1ade1c)
    }),
{
    let c=path(callback,h);let w=path(wipe,p);
    table::boundaries();
    ck::visit_ledger(|pc|table::callback(pc),27784,c);
    ck::visit_ledger(|pc|table::wipe(pc),7169,w);
    if w.len()>0 && w.last()==0x1ade1c {
        let n=ck::visits(w,0x1ade1c);
        assert(0<n<=896);
        assert(table::wipe(0x1ade1c)[n-1]==9+8*(n-1));
    }
    measured(callback,h);measured(wipe,p);
}
pub struct Applied {
    pub parent:Task,pub recipient:Task,pub callback:Trace,pub wipe:Trace,
    pub entry:int,pub acknowledged:int,pub start_wipe:int,pub finish_wipe:int,
}
pub open spec fn enclosed(x:Seq<Run>,id:nat,k:Applied)->bool {
    let h=k.recipient;let p=k.parent;let c=path(k.callback,h);let w=path(k.wipe,p);
    &&& h!=p && h.domain==id && p.domain==id
    &&& 0<=k.entry<=k.acknowledged<=k.start_wipe<=k.finish_wipe<=x.len()
    &&& k.callback.runs==x.subrange(k.entry,k.acknowledged)
    &&& k.wipe.runs==x.subrange(k.start_wipe,k.finish_wipe)
    &&& accepted(k.callback,h,k.wipe,p)
    &&& c.len()>0 && c.last()==0x1aad69 && w.len()>0 && w.last()==0x1ade1c && ck::visits(w,0x1ade1c)==896
}
pub proof fn recipient(x:Seq<Run>,id:nat,k:Applied)
    requires enclosed(x,id,k),
    ensures task(k.parent,x.subrange(k.start_wipe,k.finish_wipe))==7169,
        task(k.recipient,x.subrange(k.entry,k.acknowledged))==27784,
        FLOOR as nat<=task(k.parent,x)+task(k.recipient,x),FLOOR as nat<=domain(id,x),
{
    cuts(k.callback,k.recipient,k.wipe,k.parent);
    super::within(x,k.parent,k.start_wipe,k.finish_wipe);
    super::within(x,k.recipient,k.entry,k.acknowledged);
    super::two(id,k.parent,k.recipient,x);
}
proof fn guests(d:scope::Domains,h:scope::HostTree,x:Seq<Run>)
    requires scope::separated(d),scope::resolved(d,h,x),
    ensures scope::physical(d,h,x).is_some(),
        domain(d.service,x)+domain(d.recipient,x)<=scope::physical(d,h,x).unwrap(),
    decreases x.len(),
{
    if x.len()>0 {
        let pre=x.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies (#[trigger] pre[i])==x[i] by {}
        assert(x.last()==x[x.len()-1]);
        guests(d,h,pre);
    }
}
// Receiving a valid ingress status and observing Qwen service transport are
// distinct witnesses. The callback result does not identify a remote epoch.
pub proof fn physical(d:scope::Domains,h:scope::HostTree,x:Seq<Run>,k:Applied,q:Option<service::Route>)
    requires scope::separated(d),scope::resolved(d,h,x),enclosed(x,d.recipient,k),
        q matches Some(route) ==> service::qualified(x,d.service,k.entry,route),
    ensures scope::physical(d,h,x).is_some(),
        FLOOR as nat+(if q.is_some() {45026nat} else {0nat})<=scope::physical(d,h,x).unwrap(),
{
    guests(d,h,x);
    recipient(x,d.recipient,k);
    if let Some(route)=q {service::service(x,d.service,k.entry,route);}
}
}
