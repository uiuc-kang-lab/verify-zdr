//! Optional continuation on the unresolved lookup route: begin at the actual
//! dlsym callee, end on the CALL to pthread_create, or stop on any earlier visit.
use super::{visit_order,visit_rank,visit_ledger,visits,Class};
use crate::retired_epoch::{self as epoch,amount,authenticated as auth,client_rows,Capture,Registry,Run,Task};
#[path="checkpoint_fresh_table.rs"]
pub mod table;
use vstd::prelude::*;

verus! {

pub const ENTRY:u64=0xdb32f0;
pub const LAST:u64=0xd44222;
pub open spec fn accepted(reg:Registry,v:Capture)->bool {
    let t=v.client.unwrap();let r=auth::raw(reg,v);
    &&& v.client.is_some() && reg(t.thread) is Client && client_rows(reg,v.runs,t.thread,t.pcs)
    &&& r.len()==0 || r.first()==ENTRY
    &&& visit_order(|pc:u64|table::positions(pc),1830,r)
}
pub open spec fn progress(reg:Registry,v:Capture)->nat {
    visit_rank(|pc:u64|table::positions(pc),auth::raw(reg,v))
}
pub proof fn physical(reg:Registry,v:Capture)
    requires accepted(reg,v),
    ensures amount(reg,v.runs,None)==progress(reg,v)+auth::outside(reg,v.runs,v.client.unwrap().thread,None),
        progress(reg,v)==auth::raw(reg,v).len(),progress(reg,v)<=1830,
        progress(reg,v)>0 ==> table::positions(auth::raw(reg,v).last()).contains(progress(reg,v) as int),
{
    visit_ledger(|pc:u64|table::positions(pc),1830,auth::raw(reg,v));
    let t=v.client.unwrap();auth::split(reg,v.runs,t.thread,t.pcs);
}
pub proof fn repeated(reg:Registry,v:Capture)
    requires accepted(reg,v),auth::raw(reg,v).len()>0,auth::raw(reg,v).last()==0xdbd000,
    ensures ({
        let n=visits(auth::raw(reg,v),0xdbd000);
        &&& n==1 || n==2
        &&& n==1 ==> progress(reg,v)==913
        &&& n==2 ==> progress(reg,v)==1606
    }),
{table::landmarks();}

pub open spec fn consecutive(reg:Registry,whole:Capture,head:Capture,suffix:Capture,key_match:bool)->bool {
    let h=head.client.unwrap();let s=suffix.client.unwrap();let w=whole.client.unwrap();
    let c=Class{key_match,lookup:true};
    &&& whole.client.is_some() && head.client.is_some() && suffix.client.is_some()
    &&& h.thread==s.thread && s.thread==w.thread
    &&& whole.runs==head.runs+suffix.runs && w.pcs==h.pcs+s.pcs
    &&& super::accepted(reg,head,c) && auth::raw(reg,head).len()>0
    &&& auth::raw(reg,head).last()==super::terminal(c)
    &&& accepted(reg,suffix)
}
proof fn outside(reg:Registry,a:Seq<Run>,b:Seq<Run>,t:Task)
    ensures auth::outside(reg,a+b,t,None)==auth::outside(reg,a,t,None)+auth::outside(reg,b,t,None),
    decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);} else {
        outside(reg,a,b.drop_last(),t);assert((a+b).drop_last() =~= a+b.drop_last());
    }
}
pub proof fn joined(reg:Registry,whole:Capture,head:Capture,suffix:Capture,key_match:bool)
    requires consecutive(reg,whole,head,suffix,key_match),
    ensures amount(reg,whole.runs,None)==(if key_match {4062nat} else {4048nat})+progress(reg,suffix)
        +auth::outside(reg,whole.runs,whole.client.unwrap().thread,None),
{
    let c=Class{key_match,lookup:true};let t=whole.client.unwrap().thread;
    super::complete(reg,head,c);physical(reg,suffix);
    epoch::joined(reg,head.runs,suffix.runs,None);outside(reg,head.runs,suffix.runs,t);
}
pub proof fn through_pthread(reg:Registry,whole:Capture,head:Capture,suffix:Capture,key_match:bool)
    requires consecutive(reg,whole,head,suffix,key_match),
        auth::raw(reg,suffix).len()>0,auth::raw(reg,suffix).last()==LAST,
    ensures progress(reg,suffix)==1830,
        amount(reg,whole.runs,None)==(if key_match {5892nat} else {5878nat})
            +auth::outside(reg,whole.runs,whole.client.unwrap().thread,None),
{
    joined(reg,whole,head,suffix,key_match);physical(reg,suffix);table::landmarks();
}
}
