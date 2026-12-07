//! Count through native worker response authentication and receipt.
use crate::{instruction_count_game as game,retirement_calendar::raw,
    retired_epoch::{self as epoch,authenticated as auth,checkpoint as check,prepare,Registry}};
use check::birth::{self,selected,Creation,Trace};
use prepare::{Segment,WorkerPrefix};
#[path="worker_open_table.rs"]
pub mod table;
#[path="worker_peer_window.rs"]
pub mod peer;
use vstd::prelude::*;
verus! {
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,birth:Creation,pre:Trace,post:Trace,r:bool,io:Trace,
    valid:bool,x:Trace)
    requires super::ordered(reg,before,checkpoint,v,parts,trailer,birth,pre,post,r,io),
        selected(reg,io,birth.child).len()>0,selected(reg,io,birth.child).last()==0xd12351,
        birth::checked(reg,x,birth.creator,birth.child),
        check::visit_order(|pc|table::sites(valid,pc),if valid {8169} else {6431},selected(reg,x,birth.child)),
        ({
            let obs=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,obs)==before.runs+pre.runs+post.runs+io.runs+x.runs
        }),
    ensures ({
        let p=birth.creator;let c=birth.child;let path=selected(reg,x,c);let n=path.len();
        let result=raw::world(z,reg,src)(s,u,a,coin);
        &&& result.1.0.0==s.0.core.machine.1+12_430_546_986+super::super::length(r)+n
            +auth::outside(reg,before.runs,p,None)+birth::others(reg,pre.runs,p,c)+birth::others(reg,post.runs,p,c)
            +selected(reg,io,p).len()+birth::others(reg,io.runs,p,c)
            +selected(reg,x,p).len()+birth::others(reg,x.runs,p,c)
        &&& n<=(if valid {8169nat} else {6431nat})
        &&& n>0 && path.last()==0xa80808 ==> n==(if valid {8169nat} else {6431nat})
        &&& n>0 && path.last()==0xdb8e8c ==> valid && n==7557
    }),
{
    let c=birth.child;
    let prior=before.runs+pre.runs+post.runs+io.runs;
    let prefix:raw::Source<M,R,A,T>=|_,_,_,_,_|prior;
    super::observed(z,reg,prefix,s,u,a,coin,before,checkpoint,v,parts,trailer,birth,pre,post,r,io);
    raw::observed(z,reg,prefix,s,u,a,coin);
    table::boundaries(valid);
    check::visit_ledger(|pc|table::sites(valid,pc),if valid {8169} else {6431},selected(reg,x,c));
    birth::partition(reg,x,birth.creator,c);
    epoch::joined(reg,prior,x.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
