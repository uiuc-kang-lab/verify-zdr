//! Account for all user-mode runs in the two enrolled domains, including guest
//! initialization and previously unseen threads. Host tasks use birth-qualified
//! creator records rooted at the beginning of observation.
use crate::{instruction_count_game as game,retired_epoch as epoch};
use vstd::prelude::*;

verus! {
pub struct Domains {
    pub service:nat, pub recipient:nat, pub host:nat,
}
pub struct HostTree {
    pub enrolled:Set<epoch::Task>, pub background:Set<epoch::Task>,
    pub creator:Map<epoch::Task,epoch::Task>,
}
pub open spec fn separated(d:Domains)->bool {
    d.service!=d.recipient && d.service!=d.host && d.recipient!=d.host
}

// None signals missing/malformed lineage, including competing root/creator
// records. A task that execs retains its task lifetime. TID reuse requires
// a distinct birth key. Parent exits never remove the historical creator.
pub open spec fn host_member(host:nat,h:HostTree,t:epoch::Task)->Option<bool>
    decreases t.birth,
{
    if t.domain!=host {None}
    else if h.enrolled.contains(t) || h.background.contains(t) {
        if h.creator.contains_key(t) || (h.enrolled.contains(t) && h.background.contains(t)) {None}
        else {Some(h.enrolled.contains(t))}
    } else if h.creator.contains_key(t) {
        let p=h.creator[t];
        if p.domain==host && p.birth<t.birth {host_member(host,h,p)} else {None}
    } else {None}
}

pub open spec fn member(d:Domains,h:HostTree,t:epoch::Task)->Option<bool> {
    if t.domain==d.service || t.domain==d.recipient {Some(true)}
    else if t.domain==d.host {host_member(d.host,h,t)} else {Some(false)}
}
pub proof fn fork_inherits(d:Domains,h:HostTree,t:epoch::Task,p:epoch::Task)
    requires separated(d),p.domain==d.host,t.domain==d.host,p.birth<t.birth,
        !h.enrolled.contains(t),!h.background.contains(t),
        h.creator.contains_key(t),h.creator[t]==p,
    ensures member(d,h,t)==member(d,h,p),
{}
pub proof fn unknown_host(d:Domains,h:HostTree,t:epoch::Task)
    requires separated(d),t.domain==d.host,!h.enrolled.contains(t),!h.background.contains(t),!h.creator.contains_key(t),
    ensures member(d,h,t).is_none(),
{}

// Role assignment can refine work inside the recipient domain, but cannot
// discard a user-mode run. Unresolved host ancestry invalidates the capture.
pub enum GuestRole {Client,Recipient,Adapter}
pub open spec fn registry(d:Domains,h:HostTree,role:spec_fn(epoch::Task)->GuestRole)->epoch::Registry {
    |t:epoch::Task|
        if t.domain==d.service {epoch::Role::Service}
        else if t.domain==d.recipient {
            match role(t) {GuestRole::Client=>epoch::Role::Client,GuestRole::Recipient=>epoch::Role::Recipient,
                GuestRole::Adapter=>epoch::Role::Adapter}
        } else if t.domain==d.host && host_member(d.host,h,t)==Some(true) {epoch::Role::Adapter}
        else {epoch::Role::External}
}
pub open spec fn resolved(d:Domains,h:HostTree,r:Seq<epoch::Run>)->bool {
    forall|i:int| 0<=i<r.len() && (#[trigger] r[i]).user_mode ==> member(d,h,r[i].task).is_some()
}
pub open spec fn physical(d:Domains,h:HostTree,r:Seq<epoch::Run>)->Option<nat> decreases r.len() {
    if r.len()==0 {Some(0)} else {
        let x=r.last();
        match physical(d,h,r.drop_last()) {
            None=>None,
            Some(n)=>if !x.user_mode {Some(n)} else {
                match member(d,h,x.task) {Some(true)=>Some(n+x.n),Some(false)=>Some(n),None=>None}
            },
        }
    }
}
pub proof fn all_guest_tasks(d:Domains,h:HostTree,role:spec_fn(epoch::Task)->GuestRole,x:epoch::Run)
    requires separated(d),x.task.domain==d.service || x.task.domain==d.recipient,
    ensures member(d,h,x.task)==Some(true),epoch::included(registry(d,h,role),x)==x.user_mode,
{}
pub proof fn whole_cut(d:Domains,h:HostTree,role:spec_fn(epoch::Task)->GuestRole,r:Seq<epoch::Run>)
    requires separated(d),
    ensures resolved(d,h,r)==physical(d,h,r).is_some(),
        physical(d,h,r) matches Some(n) ==> epoch::amount(registry(d,h,role),r,None)==n,
    decreases r.len(),
{
    if r.len()>0 {
        let prefix=r.drop_last();
        assert(resolved(d,h,r)==(resolved(d,h,prefix) &&
                (!r.last().user_mode || member(d,h,r.last().task).is_some()))) by {
            assert forall|i:int| 0<=i<prefix.len() implies (#[trigger] prefix[i])==r[i] by {}
            assert forall|i:int| 0<=i<r.len() implies
                (#[trigger] r[i])==(if i<prefix.len() {prefix[i]} else {r.last()}) by {}
        }
        whole_cut(d,h,role,r.drop_last());
    }
}
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,d:Domains,h:HostTree,role:spec_fn(epoch::Task)->GuestRole,
    src:epoch::Source<M,R,A,T>,s:game::State<M,R>,u:game::Request,a:A,c:(bool,T))
    requires separated(d),
    ensures ({
        let reg=registry(d,h,role);
        let plan=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let v=src(s,u,a,c,plan);
        let step=game::native(epoch::model(z,reg,src))(s,u,a,c);
        resolved(d,h,v.runs) && epoch::matches_windows(z.profile,reg,v)
            ==> step.1.0.0==s.0.core.machine.1+physical(d,h,v.runs).unwrap()
    }),
{
    let reg=registry(d,h,role);
    let plan=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
    let v=src(s,u,a,c,plan);
    if resolved(d,h,v.runs) {
        whole_cut(d,h,role,v.runs);
        epoch::observed(z,reg,src,s,u,a,c);
    }
}
pub proof fn round<M,R,A,T>(z:game::Model<M,R,A,T>,d:Domains,h:HostTree,role:spec_fn(epoch::Task)->GuestRole,
    src:epoch::Source<M,R,A,T>,s:game::State<M,R>,u:game::Request,a:A,c:(bool,T))
    requires separated(d),crate::receipt_time_profile::valid(s.0),({
        let reg=registry(d,h,role);
        let plan=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let v=src(s,u,a,c,plan);
        &&& epoch::matches_windows(z.profile,reg,v)
        &&& physical(d,h,v.runs)==Some(game::public_cost(z.profile,plan))
    }),
    ensures ({
        let x=game::native(epoch::model(z,registry(d,h,role),src))(s,u,a,c);
        let y=game::ideal(z)((crate::receipt_time_profile::corresponding(s.0),s.1),u,a,c);
        &&& crate::receipt_time_profile::valid(x.0.0)
        &&& y==((crate::receipt_time_profile::corresponding(x.0.0),x.0.1),x.1,x.2)
    }),
{
    let plan=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
    whole_cut(d,h,role,src(s,u,a,c,plan).runs);
    epoch::physical_round(z,registry(d,h,role),src,s,u,a,c);
}

}
