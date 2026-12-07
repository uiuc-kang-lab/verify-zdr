//! A parked dispatcher, an optional parent's cutoff and an outstanding or completed datagram.
use super::super::{absent,distinct,second_create,notification,remainder};
use crate::{instruction_count_game as game,retirement_calendar::raw,
    retired_epoch::{self as epoch,authenticated as auth,checkpoint as check,prepare,Registry,Task}};
use check::birth::{self,checked,selected,others,Trace,Creation};
use prepare::{Class,Segment,WorkerPrefix};
#[path="notification_release_table.rs"]
pub mod table;
#[path="notification_receipt.rs"]
pub mod receipt;
#[path="worker_publication_window.rs"]
pub mod worker;
use vstd::prelude::*;
verus! {

// None denotes no observed successful return yet. A captured syscall PC by
// itself does not distinguish entry from a completed grant without resumption.
pub struct Kernel {
    pub timer:Option<(int,nat)>, // bytes returned, timer expirations
    pub send:Option<int>, pub close:Option<int>,
}
pub open spec fn grant(result:Option<int>,issued:nat,n:nat,ordinary:int)->bool {
    &&& result is Some ==> n>=issued && result==Some(ordinary)
    &&& n>issued ==> result==Some(ordinary)
}
pub open spec fn readout(reg:Registry,x:Trace,n:Task,published:bool,k:Kernel)->bool {
    let rows=selected(reg,x,n);let progress=rows.len();
    &&& reg(n) is Client && checked(reg,x,n,n)
    &&& birth::prefix(rows,if published {table::published::pcs()} else {table::empty::pcs()})
    &&& k.timer is Some ==> k.timer==Some((8,1))
    &&& progress>0 ==> k.timer==Some((8,1))
    &&& if published {grant(k.send,113,progress,1)} else {k.send is None}
    &&& grant(k.close,if published {182} else {682},progress,0)
}
pub enum State {BeforeSend,PendingSend,AcceptedSend,Returned,NoSend}
pub open spec fn state(published:bool,n:nat,k:Kernel)->State {
    if published && n==204 {State::Returned}
    else if !published {State::NoSend}
    else if n<113 {State::BeforeSend}
    else if k.send is None {State::PendingSend}
    else {State::AcceptedSend}
}
// Applies to the native dispatcher suffix even when its externally published
// bit 1 needs a separate worker publication witness.
pub proof fn tail_amount(reg:Registry,x:Trace,n:Task,published:bool,k:Kernel)
    requires readout(reg,x,n,published,k),
    ensures ({
        let rows=selected(reg,x,n);let fee=rows.len();
        &&& epoch::amount(reg,x.runs,None)==fee+auth::outside(reg,x.runs,n,None)
        &&& fee<=if published {204nat} else {704nat}
        &&& !published ==> k.send is None
        &&& published && fee==113 ==> rows.last()==0xdb8e8c
        &&& published && fee==114 ==> rows.last()==0xdb8e8e && k.send==Some(1)
        &&& published && fee==113 && k.send is None ==> state(published,fee,k) is PendingSend
        &&& published && 113<=fee<204 && k.send==Some(1) ==> state(published,fee,k) is AcceptedSend
        &&& published && fee==204 ==> state(published,fee,k) is Returned && rows.last()==0xa7ef66
        &&& !published && fee==704 ==> rows.last()==0xa7ef66 && k.close==Some(0)
    }),
{
    table::published::length();table::empty::length();
    table::published::boundaries();table::empty::boundaries();
    let rows=selected(reg,x,n);
    if rows.len()>0 {assert(rows.last()==rows[rows.len()-1]);}
    assert forall|i:int| 0<=i<x.runs.len() implies ({
        let row=#[trigger] x.runs[i];row.task==n && row.user_mode ==> x.pcs[i].len()==row.n
    }) by {}
    birth::startup::amounts(reg,x,n);
}
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,first:Creation,second:Creation,
    pre:Trace,mid:Trace,post:Trace,x:Trace,r:bool,zero:bool,delay:Trace,tail:Trace,k:Kernel)
    requires prepare::at_birth(reg,before,checkpoint,v,Class{warm_statx:true,key_match:false},
            check::Class{key_match:false,lookup:false},None,parts,trailer),
        birth::supported(reg,pre,Trace{runs:Seq::empty(),pcs:Seq::empty()},before.client.unwrap().thread,first.child,first),
        absent(before.runs,first.child),distinct(first,second,reg),
        absent(before.runs,second.child),absent(pre.runs,second.child),absent(mid.runs,second.child),
        checked(reg,mid,first.creator,first.child),selected(reg,mid,first.creator)==second_create(),
        checked(reg,post,first.creator,first.child),checked(reg,post,first.creator,second.child),
        selected(reg,mid,first.child).len()==0 && selected(reg,post,first.child).len()==0,
        selected(reg,post,first.creator).len()==0 && selected(reg,post,second.child)==notification::child(),
        absent(x.runs,first.child),absent(x.runs,first.creator),super::accepted(reg,x,second.child,r),
        selected(reg,x,second.child).len()==super::length(r),
        absent(delay.runs,first.child),absent(delay.runs,second.child),
        checked(reg,delay,first.creator,first.creator),
        birth::prefix(selected(reg,delay,first.creator),if zero {table::coordinator::pcs()} else {Seq::empty()}),
        absent(tail.runs,first.child),absent(tail.runs,first.creator),
        readout(reg,tail,second.child,zero,k),
        k.timer is Some && zero ==> selected(reg,delay,first.creator).len()==392,
        ({
            let obs=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,obs)==before.runs+pre.runs+mid.runs+post.runs+x.runs+delay.runs+tail.runs
        }),
    ensures ({
        let p=first.creator;let c=first.child;let n=second.child;
        let parent=selected(reg,delay,p).len();let d=selected(reg,tail,n).len();
        let y=raw::world(z,reg,src)(s,u,a,coin);
        &&& y.1.0.0==s.0.core.machine.1+12_430_531_623+super::length(r)+parent+d
            +auth::outside(reg,before.runs,p,None)+others(reg,pre.runs,p,c)+others(reg,mid.runs,p,c)
            +remainder(reg,post.runs,p,c,n)+auth::outside(reg,x.runs,n,None)
            +auth::outside(reg,delay.runs,p,None)+auth::outside(reg,tail.runs,n,None)
        &&& parent<=if zero {392nat} else {0nat}
        &&& d<=if zero {204nat} else {704nat}
        &&& zero && d==113 && k.send is None ==> state(zero,d,k) is PendingSend
        &&& zero && 113<=d<204 && k.send==Some(1) ==> state(zero,d,k) is AcceptedSend
        &&& zero && d==204 ==> k.send==Some(1) && k.close==Some(0)
        &&& !zero ==> k.send is None
    }),
{
    let p=first.creator;let n=second.child;
    let prefix=before.runs+pre.runs+mid.runs+post.runs+x.runs;
    let prev:raw::Source<M,R,A,T>=|_,_,_,_,_|prefix;
    super::observed(z,reg,prev,s,u,a,coin,before,checkpoint,v,parts,trailer,first,second,pre,mid,post,x,r);
    raw::observed(z,reg,prev,s,u,a,coin);
    table::coordinator::length();
    assert forall|i:int| 0<=i<delay.runs.len() implies ({
        let row=#[trigger] delay.runs[i];row.task==p && row.user_mode ==> delay.pcs[i].len()==row.n
    }) by {}
    birth::startup::amounts(reg,delay,p);
    tail_amount(reg,tail,n,zero,k);
    epoch::joined(reg,prefix,delay.runs,None);
    epoch::joined(reg,prefix+delay.runs,tail.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
