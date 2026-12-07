//! Arbitrary retirement cuts for the candidate sender on the registered stream classes.
use crate::{retired_epoch::{self as ep,checkpoint as ck,authenticated as auth,Registry,Task}};
use ck::birth::{checked,selected,Trace};
#[path="stack_send_table.rs"]
pub mod table;
use vstd::prelude::*;
verus! {
pub enum Phase { First, Short, ColdInterrupt, WarmInterrupt, Finish }
pub open spec fn sites(p:Phase,pc:u64)->Seq<int> {
    match p {Phase::First=>table::first(pc),Phase::Short=>table::short_write(pc),
        Phase::ColdInterrupt=>table::cold_interrupt(pc),Phase::WarmInterrupt=>table::warm_interrupt(pc),
        Phase::Finish=>table::finish(pc)}
}
pub open spec fn width(p:Phase)->nat {
    match p {Phase::First=>15301,Phase::Short=>97,Phase::ColdInterrupt=>161,Phase::WarmInterrupt=>153,Phase::Finish=>142}
}
pub open spec fn end(p:Phase)->u64 {if p is Finish {0xa7e034} else {0xdb9e8c}}
pub open spec fn qualified(reg:Registry,t:Task,x:Trace,p:Phase)->bool {
    &&& reg(t) is Client && checked(reg,x,t,t)
    &&& ck::visit_order(|pc|sites(p,pc),width(p),selected(reg,x,t))
}
pub proof fn cut(reg:Registry,t:Task,x:Trace,p:Phase)
    requires qualified(reg,t,x,p),
    ensures ({
        let path=selected(reg,x,t);let n=path.len();
        &&& n==ck::visit_rank(|pc|sites(p,pc),path) && n<=width(p)
        &&& n>0 && path.last()==end(p) ==> n==width(p)
        &&& ep::amount(reg,x.runs,None)==n+auth::outside(reg,x.runs,t,None)
    }),
{
    table::bounds();
    ck::visit_ledger(|pc|sites(p,pc),width(p),selected(reg,x,t));
    match p {Phase::First=>{},Phase::Short=>{},Phase::ColdInterrupt=>{},Phase::WarmInterrupt=>{},Phase::Finish=>{}}
    assert forall|i:int| 0<=i<x.runs.len() implies ({
        let row=#[trigger] x.runs[i];row.task==t && row.user_mode ==> x.pcs[i].len()==row.n
    }) by {}
    ck::birth::startup::amounts(reg,x,t);
}
// All complete phases and the current partial phase retain their other-task charges.
pub struct Completed { pub phase:Phase,pub trace:Trace }
pub open spec fn done(reg:Registry,t:Task,r:Seq<Completed>)->bool decreases r.len() {
    if r.len()==0 {true} else {
        let e=r.last();let path=selected(reg,e.trace,t);
        &&& done(reg,t,r.drop_last()) && qualified(reg,t,e.trace,e.phase)
        &&& path.len()>0 && path.last()==end(e.phase)
    }
}
pub open spec fn runs(r:Seq<Completed>)->Seq<ep::Run> decreases r.len() {
    if r.len()==0 {seq![]} else {runs(r.drop_last())+r.last().trace.runs}
}
pub open spec fn count(r:Seq<Completed>)->nat decreases r.len() {
    if r.len()==0 {0} else {count(r.drop_last())+width(r.last().phase)}
}
pub open spec fn outside(reg:Registry,t:Task,r:Seq<Completed>)->nat decreases r.len() {
    if r.len()==0 {0} else {outside(reg,t,r.drop_last())+auth::outside(reg,r.last().trace.runs,t,None)}
}
proof fn total(reg:Registry,t:Task,r:Seq<Completed>)
    requires done(reg,t,r),
    ensures ep::amount(reg,runs(r),None)==count(r)+outside(reg,t,r),
    decreases r.len(),
{
    if r.len()>0 {
        let e=r.last();
        total(reg,t,r.drop_last());cut(reg,t,e.trace,e.phase);
        ep::joined(reg,runs(r.drop_last()),e.trace.runs,None);
    }
}
pub proof fn observed(reg:Registry,t:Task,r:Seq<Completed>,x:Trace,p:Phase)
    requires done(reg,t,r),qualified(reg,t,x,p),
    ensures ep::amount(reg,runs(r)+x.runs,None)==count(r)+ck::visit_rank(|pc|sites(p,pc),selected(reg,x,t))
        +outside(reg,t,r)+auth::outside(reg,x.runs,t,None),
{
    total(reg,t,r);cut(reg,t,x,p);ep::joined(reg,runs(r),x.runs,None);
}
}
