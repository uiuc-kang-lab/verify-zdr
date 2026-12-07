//! First worker creation and alternate-stack startup with the creator parked after clone3.
use super::{checked,others,partition,selected,Creation,Trace};
use crate::{instruction_count_game as game,retirement_calendar::raw,
    retired_epoch::{self as epoch,authenticated as auth,checkpoint as check,prepare,Registry}};
use prepare::{Class,Segment,WorkerPrefix};
#[path="worker_altstack_table.rs"]
pub mod table;
#[path="worker_transport_window.rs"]
pub mod transport;
use vstd::prelude::*;
verus! {
pub open spec fn length(r:bool)->nat {if r {3814} else {3785}}
pub open spec fn starts(reg:Registry,before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,birth:Creation,pre:Trace,post:Trace,r:bool)->bool {
        &&& prepare::at_birth(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
            check::Class{key_match:false,lookup:false},None,parts,trailer)
        &&& birth.creator==before.client.unwrap().thread && birth.child.domain==birth.creator.domain
        &&& birth.creator.birth<birth.child.birth && birth.result_tid==birth.child.tid && birth.result_tid>0
        &&& birth.syscall==435 && birth.rip==0xdeb867 && reg(birth.creator) is Client && reg(birth.child) is Client
        &&& forall|i:int| 0<=i<before.runs.len() ==> (#[trigger] before.runs[i]).task!=birth.child
        &&& forall|i:int| 0<=i<pre.runs.len() ==> (#[trigger] pre.runs[i]).task!=birth.child
        &&& checked(reg,pre,birth.creator,birth.child) && selected(reg,pre,birth.creator)==table::parent::pcs()
        &&& selected(reg,pre,birth.child).len()==0
        &&& checked(reg,post,birth.creator,birth.child) && selected(reg,post,birth.creator).len()==0
        &&& check::visit_order(|pc|table::child::sites(r,pc),length(r),selected(reg,post,birth.child))
}
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,birth:Creation,pre:Trace,post:Trace,r:bool)
    requires starts(reg,before,checkpoint,v,parts,trailer,birth,pre,post,r),
        ({
            let obs=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,obs)==before.runs+pre.runs+post.runs
        }),
    ensures ({
        let p=birth.creator;let c=birth.child;let path=selected(reg,post,c);let n=path.len();
        let result=raw::world(z,reg,src)(s,u,a,coin);
        &&& result.1.0.0==s.0.core.machine.1+12_430_528_245+n
            +auth::outside(reg,before.runs,p,None)+others(reg,pre.runs,p,c)+others(reg,post.runs,p,c)
        &&& n<=length(r)
        &&& n>0 && path.last()==0xd5956b ==> n==length(r)
    }),
{
    let p=birth.creator;let c=birth.child;
    prepare::pthread_amount(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
        check::Class{key_match:false,lookup:false},None,parts,trailer);
    table::parent::length();table::child::boundaries(r);
    check::visit_ledger(|pc|table::child::sites(r,pc),length(r),selected(reg,post,c));
    partition(reg,pre,p,c);partition(reg,post,p,c);
    epoch::joined(reg,before.runs,pre.runs,None);
    epoch::joined(reg,before.runs+pre.runs,post.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
