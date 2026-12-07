//! Selected post-notice progress, allowing external helper instructions within each observation.
use super::*;
#[path="private_notice_pcs.rs"]
pub mod table;
use vstd::prelude::*;
verus! {
pub open spec fn local(all:Seq<u64>)->Seq<u64>
    decreases all.len(),
{
    if all.len()==0 {seq![]} else {
        let before=local(all.drop_last());let pc=all.last();
        if table::sites(pc).len()>0 {before.push(pc)} else {before}
    }
}
proof fn subset(all:Seq<u64>)
    ensures local(all).len()<=all.len(),
    decreases all.len(),
{
    if all.len()>0 {subset(all.drop_last());}
}
pub open spec fn selected(x:Trace,p:Task)->Seq<u64> {local(path(x,p))}
pub open spec fn fits(x:Trace,p:Task)->bool {
    birth::checked(registry(p),x,p,p) && ck::visit_order(|pc|table::sites(pc),256,selected(x,p))
}
pub open spec fn rest(x:Trace,p:Task)->nat {(task(p,x.runs)-selected(x,p).len()) as nat}
pub proof fn cut(x:Trace,p:Task)
    requires fits(x,p),
    ensures ({
        let s=selected(x,p);
        &&& s.len()<=256 && s.len()==ck::visit_rank(|pc|table::sites(pc),s)
        &&& task(p,x.runs)==s.len()+rest(x,p)
        &&& s.len()>0 && s.last()==0x1a77d7 ==> s.len()==256
    }),
{
    measured(x,p);subset(path(x,p));table::boundaries();
    ck::visit_ledger(|pc|table::sites(pc),256,selected(x,p));
}
// At any common instruction occurrence the additional charge is exactly the
// unmatched callee work, including a stop within a call.
pub proof fn same_visit(a:Trace,p:Task,b:Trace,q:Task,pc:u64)
    requires fits(a,p),fits(b,q),
        selected(a,p).len()>0,selected(b,q).len()>0,
        selected(a,p).last()==pc,selected(b,q).last()==pc,
        ck::visits(selected(a,p),pc)==ck::visits(selected(b,q),pc),
    ensures selected(a,p).len()==selected(b,q).len(),
        task(p,a.runs)+rest(b,q)==task(q,b.runs)+rest(a,p),
{
    cut(a,p);cut(b,q);
}
pub proof fn physical(d:scope::Domains,h:scope::HostTree,x:Seq<Run>,k:Applied,stage:Trace,
    start:int,end:int,q:Option<service::Route>)
    requires scope::separated(d),scope::resolved(d,h,x),enclosed(x,d.recipient,k),
        0<=start<=end<=k.entry,stage.runs==x.subrange(start,end),fits(stage,k.parent),
        selected(stage,k.parent).len()>0,selected(stage,k.parent).last()==0x1a77d7,
        q matches Some(route) ==> service::qualified(x,d.service,k.entry,route),
    ensures 35209+rest(stage,k.parent)<=domain(d.recipient,x),scope::physical(d,h,x).is_some(),
        35209+rest(stage,k.parent)+(if q.is_some() {45026nat} else {0nat})<=scope::physical(d,h,x).unwrap(),
{
    cut(stage,k.parent);recipient(x,d.recipient,k);
    super::super::split(x,k.parent,start,end,k.start_wipe);
    super::super::split(x,k.parent,start,k.start_wipe,k.finish_wipe);
    super::super::within(x,k.parent,start,k.finish_wipe);
    super::super::within(x,k.recipient,k.entry,k.acknowledged);
    super::super::two(d.recipient,k.parent,k.recipient,x);
    guests(d,h,x);
    if let Some(route)=q {service::service(x,d.service,k.entry,route);}
}
}
