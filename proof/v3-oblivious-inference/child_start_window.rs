//! Client worker retirement from the first glibc instruction to the genuine closure.
use crate::{instruction_count_game as game, retirement_calendar::raw,
    retired_epoch::{self as epoch, authenticated as auth, checkpoint as check, Registry,Task,prepare}};
use check::birth::{self,Trace,Creation};
use prepare::{Class,Segment,WorkerPrefix};
#[path="child_start_table.rs"]
pub mod table;
use vstd::prelude::*;
verus! {

pub open spec fn length(r:bool)->nat {if r {2377} else {2348}}
pub open spec fn progress(reg:Registry,x:Trace,child:Task,r:bool)->nat {
    check::visit_rank(|pc|table::sites(r,pc),birth::selected(reg,x,child))
}
pub open spec fn accepted(reg:Registry,x:Trace,child:Task,r:bool)->bool {
    &&& reg(child) is Client && x.runs.len()==x.pcs.len()
    &&& forall|i:int| 0<=i<x.runs.len() ==> {
        let row=#[trigger] x.runs[i];row.task==child && row.user_mode ==> x.pcs[i].len()==row.n
    }
    &&& check::visit_order(|pc|table::sites(r,pc),length(r),birth::selected(reg,x,child))
}
pub proof fn physical(reg:Registry,x:Trace,child:Task,r:bool)
    requires accepted(reg,x,child,r),
    ensures epoch::amount(reg,x.runs,None)==progress(reg,x,child,r)+auth::outside(reg,x.runs,child,None),
        progress(reg,x,child,r)<=length(r),
        birth::selected(reg,x,child).len()>0 && birth::selected(reg,x,child).last()==0xd5956b
            ==> progress(reg,x,child,r)==length(r),
    decreases x.runs.len(),
{
    let pcs=birth::selected(reg,x,child);
    check::visit_ledger(|pc|table::sites(r,pc),length(r),pcs);
    table::boundaries(r);
    amounts(reg,x,child);
}
pub(super) proof fn amounts(reg:Registry,x:Trace,child:Task)
    requires x.runs.len()==x.pcs.len(),forall|i:int| 0<=i<x.runs.len() ==> {
        let row=#[trigger] x.runs[i];row.task==child && row.user_mode ==> x.pcs[i].len()==row.n
    },
    ensures epoch::amount(reg,x.runs,None)==birth::selected(reg,x,child).len()+auth::outside(reg,x.runs,child,None),
    decreases x.runs.len(),
{
    if x.runs.len()>0 {
        let pre=Trace{runs:x.runs.drop_last(),pcs:x.pcs.drop_last()};
        assert forall|i:int| 0<=i<pre.runs.len() implies #[trigger] pre.runs[i]==x.runs[i] && pre.pcs[i]==x.pcs[i] by {}
        assert(x.runs.last()==x.runs[x.runs.len()-1] && x.pcs.last()==x.pcs[x.pcs.len()-1]);
        amounts(reg,pre,child);
    }
}

// The child path has been checked on the warm scalar, cache-miss creation
// witness. Once it reaches start_thread, each other task keeps its own fee.
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,pre:Trace,post:Trace,birth:Creation,x:Trace,r:bool)
    requires prepare::at_birth(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
            check::Class{key_match:false,lookup:false},None,parts,trailer),
        birth::supported(reg,pre,post,before.client.unwrap().thread,birth.child,birth),
        forall|i:int| 0<=i<before.runs.len() ==> (#[trigger] before.runs[i]).task!=birth.child,
        birth::selected(reg,post,birth.child)==birth::table::child(),
        accepted(reg,x,birth.child,r),
        ({
            let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,p)==before.runs+(pre.runs+post.runs)+x.runs
        }),
    ensures ({
        let parent=before.client.unwrap().thread;let child=birth.child;
        let y=raw::world(z,reg,src)(s,u,a,coin);
        y.1.0.0==s.0.core.machine.1+12_430_528_257+birth::selected(reg,post,parent).len()
            +progress(reg,x,child,r)+auth::outside(reg,before.runs,parent,None)+birth::others(reg,pre.runs,parent,child)
            +birth::others(reg,post.runs,parent,child)+auth::outside(reg,x.runs,child,None)
    }),
{
    let parent=before.client.unwrap().thread;let child=birth.child;
    prepare::pthread_amount(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
        check::Class{key_match:false,lookup:false},None,parts,trailer);
    birth::table::lengths();
    birth::fork_amount(reg,pre,post,parent,child,birth);
    physical(reg,x,child,r);
    epoch::joined(reg,before.runs,pre.runs+post.runs,None);
    epoch::joined(reg,before.runs+(pre.runs+post.runs),x.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
