//! Enrolled dispatcher-first path through the blocking timer read instruction.
use super::{absent,distinct,second_create,notification,remainder};
use crate::{instruction_count_game as game,retirement_calendar::raw,
    retired_epoch::{self as epoch,authenticated as auth,checkpoint as check,prepare,Registry,Task,Run}};
use check::birth::{self,checked,selected,others,Trace,Creation};
use prepare::{Class,Segment,WorkerPrefix};
#[path="notification_start_table.rs"]
pub mod sites;
#[path="notification_release.rs"]
pub mod release;
use vstd::prelude::*;
verus! {

pub open spec fn length(registered:bool)->nat {if registered {3291} else {3262}}
pub open spec fn accepted(reg:Registry,x:Trace,n:Task,r:bool)->bool {
    &&& checked(reg,x,n,n) && reg(n) is Client
    &&& check::visit_order(|pc|sites::sites(r,pc),length(r),selected(reg,x,n))
}

pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,first:Creation,second:Creation,
    pre:Trace,mid:Trace,post:Trace,x:Trace,r:bool)
    requires prepare::at_birth(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
            check::Class{key_match:false,lookup:false},None,parts,trailer),
        birth::supported(reg,pre,Trace{runs:Seq::empty(),pcs:Seq::empty()},before.client.unwrap().thread,first.child,first),
        absent(before.runs,first.child),distinct(first,second,reg),
        absent(before.runs,second.child),absent(pre.runs,second.child),absent(mid.runs,second.child),
        checked(reg,mid,first.creator,first.child),selected(reg,mid,first.creator)==second_create(),
        checked(reg,post,first.creator,first.child),checked(reg,post,first.creator,second.child),
        selected(reg,mid,first.child).len()==0 && selected(reg,post,first.child).len()==0,
        selected(reg,post,first.creator).len()==0 && selected(reg,post,second.child)==notification::child(),
        absent(x.runs,first.child),absent(x.runs,first.creator),accepted(reg,x,second.child,r),
        ({
            let obs=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,obs)==before.runs+pre.runs+mid.runs+post.runs+x.runs
        }),
    ensures ({
        let p=first.creator;let c=first.child;let n=second.child;let pcs=selected(reg,x,n);
        let y=raw::world(z,reg,src)(s,u,a,coin);
        &&& y.1.0.0==s.0.core.machine.1+12_430_531_623+pcs.len()+auth::outside(reg,before.runs,p,None)
            +others(reg,pre.runs,p,c)+others(reg,mid.runs,p,c)+remainder(reg,post.runs,p,c,n)+auth::outside(reg,x.runs,n,None)
        &&& pcs.len()<=length(r)
        &&& pcs.len()>0 && pcs.last()==0xdb8e8c ==> pcs.len()==length(r)
    }),
{
    let p=first.creator;let c=first.child;let n=second.child;
    let initial=before.runs+pre.runs+mid.runs+post.runs;
    let prev:raw::Source<M,R,A,T>=|_,_,_,_,_|initial;
    notification::returns();birth::table::lengths();
    assert(selected(reg,post,p)==Seq::<u64>::empty());
    assert(selected(reg,mid,c)+selected(reg,post,c) =~= Seq::<u64>::empty());
    assert(birth::prefix(selected(reg,post,p),notification::parent())) by {assert(notification::parent().take(0) =~= Seq::<u64>::empty());}
    assert(birth::prefix(selected(reg,post,n),notification::child())) by {assert(notification::child().take(6) =~= notification::child());}
    assert(birth::siblings::child_prefix(Seq::empty(),r)) by {assert(birth::table::child().take(0) =~= Seq::<u64>::empty());}
    super::observed(z,reg,prev,s,u,a,coin,before,checkpoint,v,parts,trailer,first,second,pre,mid,post,r);
    raw::observed(z,reg,prev,s,u,a,coin);
    let pcs=selected(reg,x,n);
    check::visit_ledger(|pc|sites::sites(r,pc),length(r),pcs);
    sites::boundaries(r);
    // For client user rows checked() gives the number of PCs in that row.
    assert forall|i:int| 0<=i<x.runs.len() implies ({
        let row=#[trigger] x.runs[i];row.task==n && row.user_mode ==> x.pcs[i].len()==row.n
    }) by {}
    birth::startup::amounts(reg,x,n);
    epoch::joined(reg,initial,x.runs,None);raw::observed(z,reg,src,s,u,a,coin);
}
}
