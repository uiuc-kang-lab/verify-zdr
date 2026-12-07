//! Capture the second pthread creation in the authenticated client's original observer.
use super::{self as birth,checked,selected,others,partition,prefix,Creation,Trace,siblings,table};
use crate::{instruction_count_game as game, retirement_calendar::raw,
    retired_epoch::{self as epoch,authenticated as auth,checkpoint as check,prepare,Registry,Task,Run}};
use prepare::{Class,Segment,WorkerPrefix};
#[path="dispatcher_birth_table.rs"]
pub mod notification;
#[path="notification_wait.rs"]
pub mod wait;
use vstd::prelude::*;
verus! {

pub open spec fn second_create()->Seq<u64> {table::parent()+siblings::dispatcher::pcs()+notification::pcs()}
pub open spec fn absent(r:Seq<Run>,t:Task)->bool {
    forall|i:int| 0<=i<r.len() ==> (#[trigger] r[i]).task!=t
}
pub open spec fn distinct(a:Creation,b:Creation,reg:Registry)->bool {
    &&& b.creator==a.creator && b.child.domain==a.creator.domain
    &&& a.child.birth<b.child.birth && b.child.tid!=a.child.tid && b.child.tid!=a.creator.tid
    &&& b.result_tid==b.child.tid && b.result_tid>0 && (reg(b.child) is Client)
    &&& b.rip==0xdeb867 && b.syscall==435
}
pub open spec fn remainder(reg:Registry,r:Seq<Run>,p:Task,c:Task,n:Task)->nat decreases r.len() {
    if r.len()==0 {0} else {
        let row=r.last();
        remainder(reg,r.drop_last(),p,c,n)+if epoch::included(reg,row) && row.task!=p && row.task!=c && row.task!=n {row.n} else {0}
    }
}
proof fn third(reg:Registry,x:Trace,p:Task,c:Task,n:Task)
    requires p!=n,c!=n,checked(reg,x,p,n),
    ensures others(reg,x.runs,p,c)==selected(reg,x,n).len()+remainder(reg,x.runs,p,c,n),
    decreases x.runs.len(),
{
    if x.runs.len()>0 {
        let pre=Trace{runs:x.runs.drop_last(),pcs:x.pcs.drop_last()};
        assert forall|i:int| 0<=i<pre.runs.len() implies #[trigger] pre.runs[i]==x.runs[i] && pre.pcs[i]==x.pcs[i] by {}
        assert(x.runs.last()==x.runs[x.runs.len()-1] && x.pcs.last()==x.pcs[x.pcs.len()-1]);
        third(reg,pre,p,c,n);
    }
}

// A host can stop a run inside the second pthread_create before any new
// lifetime exists. No successful second birth is required for this prefix.
pub proof fn pending<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,first:Creation,pre:Trace,mid:Trace,registered:bool)
    requires prepare::at_birth(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
            check::Class{key_match:false,lookup:false},None,parts,trailer),
        birth::supported(reg,pre,Trace{runs:Seq::empty(),pcs:Seq::empty()},before.client.unwrap().thread,first.child,first),
        absent(before.runs,first.child),checked(reg,mid,first.creator,first.child),
        prefix(selected(reg,mid,first.creator),second_create()),
        siblings::child_prefix(selected(reg,mid,first.child),registered),
        ({
            let observation=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,observation)==before.runs+pre.runs+mid.runs
        }),
    ensures ({
        let p=first.creator;let c=first.child;
        let w=selected(reg,mid,c).len();let parent=selected(reg,mid,p).len();
        let y=raw::world(z,reg,src)(s,u,a,coin);
        &&& w<=6+birth::startup::length(registered) && parent<=3366
        &&& y.1.0.0==s.0.core.machine.1+12_430_528_251+w+parent+auth::outside(reg,before.runs,p,None)
            +others(reg,pre.runs,p,c)+others(reg,mid.runs,p,c)
    }),
{
    let p=first.creator;let c=first.child;
    prepare::pthread_amount(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
        check::Class{key_match:false,lookup:false},None,parts,trailer);
    let worker=selected(reg,mid,c);
    if worker.len()>6 {
        check::visit_ledger(|pc|birth::startup::table::sites(registered,pc),birth::startup::length(registered),worker.skip(6));
    }
    table::lengths();siblings::dispatcher::length();notification::length();
    partition(reg,pre,p,c);partition(reg,mid,p,c);
    epoch::joined(reg,before.runs,pre.runs,None);epoch::joined(reg,before.runs+pre.runs,mid.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}

pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,first:Creation,second:Creation,
    pre:Trace,mid:Trace,post:Trace,registered:bool)
    requires prepare::at_birth(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
            check::Class{key_match:false,lookup:false},None,parts,trailer),
        birth::supported(reg,pre,Trace{runs:Seq::empty(),pcs:Seq::empty()},before.client.unwrap().thread,first.child,first),
        absent(before.runs,first.child), distinct(first,second,reg),
        absent(before.runs,second.child),absent(pre.runs,second.child),absent(mid.runs,second.child),
        checked(reg,mid,first.creator,first.child),selected(reg,mid,first.creator)==second_create(),
        checked(reg,post,first.creator,first.child),checked(reg,post,first.creator,second.child),
        prefix(selected(reg,post,first.creator),notification::parent()),
        prefix(selected(reg,post,second.child),notification::child()),
        siblings::child_prefix(selected(reg,mid,first.child)+selected(reg,post,first.child),registered),
        ({
            let observation=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,observation)==before.runs+pre.runs+mid.runs+post.runs
        }),
    ensures ({
        let p=first.creator;let c=first.child;let n=second.child;
        let w=selected(reg,mid,c).len()+selected(reg,post,c).len();
        let tail=selected(reg,post,p).len()+selected(reg,post,n).len();
        let y=raw::world(z,reg,src)(s,u,a,coin);
        &&& w<=6+birth::startup::length(registered) && tail<=40
        &&& y.1.0.0==s.0.core.machine.1+12_430_531_617+w+tail+auth::outside(reg,before.runs,p,None)
            +others(reg,pre.runs,p,c)+others(reg,mid.runs,p,c)+remainder(reg,post.runs,p,c,n)
    }),
{
    let p=first.creator;let c=first.child;let n=second.child;
    prepare::pthread_amount(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
        check::Class{key_match:false,lookup:false},None,parts,trailer);
    let worker=selected(reg,mid,c)+selected(reg,post,c);
    if worker.len()>6 {
        check::visit_ledger(|pc|birth::startup::table::sites(registered,pc),birth::startup::length(registered),worker.skip(6));
    }
    table::lengths();siblings::dispatcher::length();notification::length();notification::returns();
    partition(reg,pre,p,c);partition(reg,mid,p,c);partition(reg,post,p,c);third(reg,post,p,c,n);
    epoch::joined(reg,before.runs,pre.runs,None);epoch::joined(reg,before.runs+pre.runs,mid.runs,None);
    epoch::joined(reg,before.runs+pre.runs+mid.runs,post.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
