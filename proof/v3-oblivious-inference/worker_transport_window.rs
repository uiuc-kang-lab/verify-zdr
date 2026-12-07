//! Retired user instructions after the original closure has been reached.
use super::{length,starts};
use crate::{instruction_count_game as game, retirement_calendar::raw,
    retired_epoch::{self as epoch,authenticated as auth,checkpoint as check,prepare,Registry}};
use check::birth::{self,selected,Creation,Trace};
use prepare::{Segment,WorkerPrefix};
#[path="worker_transport_table.rs"]
pub mod table;
#[path="worker_open_window.rs"]
pub mod open;
use vstd::prelude::*;
verus! {

pub open spec fn ordered(reg:Registry,before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,birth:Creation,pre:Trace,post:Trace,r:bool,io:Trace)->bool {
    &&& starts(reg,before,checkpoint,v,parts,trailer,birth,pre,post,r)
    &&& selected(reg,post,birth.child).len()>0
    &&& selected(reg,post,birth.child).last()==0xd5956b
    &&& birth::checked(reg,io,birth.creator,birth.child)
    &&& check::visit_order(|pc|table::sites(pc),18741,selected(reg,io,birth.child))
}

pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,birth:Creation,pre:Trace,post:Trace,r:bool,io:Trace)
    requires ordered(reg,before,checkpoint,v,parts,trailer,birth,pre,post,r,io),
        ({
            let obs=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,obs)==before.runs+pre.runs+post.runs+io.runs
        }),
    ensures ({
        let p=birth.creator;let c=birth.child;let path=selected(reg,io,c);let n=path.len();
        let result=raw::world(z,reg,src)(s,u,a,coin);
        &&& result.1.0.0==s.0.core.machine.1+12_430_528_245+length(r)+n
            +auth::outside(reg,before.runs,p,None)+birth::others(reg,pre.runs,p,c)+birth::others(reg,post.runs,p,c)
            +selected(reg,io,p).len()+birth::others(reg,io.runs,p,c)
        &&& n<=18741
        &&& n>0 && path.last()==0xdb8e8c ==> n==17463 || n==18452
        &&& n>0 && path.last()==0xd12351 ==> n==18741
    }),
{
    let c=birth.child;
    let prior=before.runs+pre.runs+post.runs;
    let prefix:raw::Source<M,R,A,T>=|_,_,_,_,_|prior;
    super::observed(z,reg,prefix,s,u,a,coin,before,checkpoint,v,parts,trailer,birth,pre,post,r);
    raw::observed(z,reg,prefix,s,u,a,coin);
    table::boundaries();
    check::visit_ledger(|pc|table::sites(pc),18741,selected(reg,io,c));
    birth::partition(reg,io,birth.creator,c);
    epoch::joined(reg,prior,io.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
