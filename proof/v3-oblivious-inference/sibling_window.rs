//! Aggregate retirement at any parent/worker position from clone to the next two handoffs.
use super::{self as birth,Trace,Creation,table,checked,selected,others,partition,prefix,startup};
use crate::{instruction_count_game as game, retirement_calendar::raw,
    retired_epoch::{self as epoch, authenticated as auth,checkpoint as check,prepare,Registry,Task}};
use prepare::{Class,Segment,WorkerPrefix};
#[path="dispatcher_parent_table.rs"]
pub mod dispatcher;
use vstd::prelude::*;
verus! {

pub open spec fn child_prefix(pcs:Seq<u64>,r:bool)->bool {
    if pcs.len()<=6 { prefix(pcs,table::child()) }
    else {
        &&& pcs.take(6)==table::child()
        &&& check::visit_order(|pc|startup::table::sites(r,pc),startup::length(r),pcs.skip(6))
    }
}

pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,pre:Trace,post:Trace,b:Creation,r:bool)
    requires prepare::at_birth(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
            check::Class{key_match:false,lookup:false},None,parts,trailer),
        birth::supported(reg,pre,Trace{runs:Seq::empty(),pcs:Seq::empty()},before.client.unwrap().thread,b.child,b),
        forall|i:int| 0<=i<before.runs.len() ==> (#[trigger] before.runs[i]).task!=b.child,
        checked(reg,post,b.creator,b.child),
        prefix(selected(reg,post,b.creator),table::parent()+dispatcher::pcs()),
        child_prefix(selected(reg,post,b.child),r),
        ({
            let observation=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,observation)==before.runs+pre.runs+post.runs
        }),
    ensures ({
        let p=selected(reg,post,b.creator).len();let c=selected(reg,post,b.child).len();
        let y=raw::world(z,reg,src)(s,u,a,coin);
        &&& p<=2472 && c<=6+startup::length(r)
        &&& y.1.0.0==s.0.core.machine.1+12_430_528_251+p+c+auth::outside(reg,before.runs,b.creator,None)
            +others(reg,pre.runs,b.creator,b.child)+others(reg,post.runs,b.creator,b.child)
    }),
{
    prepare::pthread_amount(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
        check::Class{key_match:false,lookup:false},None,parts,trailer);
    let child=selected(reg,post,b.child);
    if child.len()>6 {
        check::visit_ledger(|pc|startup::table::sites(r,pc),startup::length(r),child.skip(6));
    }
    table::lengths();dispatcher::length();
    partition(reg,pre,b.creator,b.child);partition(reg,post,b.creator,b.child);
    epoch::joined(reg,before.runs,pre.runs,None);
    epoch::joined(reg,before.runs+pre.runs,post.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
