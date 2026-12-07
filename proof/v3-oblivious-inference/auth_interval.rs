//! Count the complete authenticated client interval, including every callee.
//! Raw rows from other tasks may interleave, even when they retire at the same RIP.
use super::{amount,client_rows,entry_retirement,entry_window,included,Capture,Component,Registry,Run,Task};
use crate::instruction_count_game::entry;
#[path="auth_interval_table.rs"]
pub mod table;
use vstd::prelude::*;

verus! {

pub open spec fn length(key_match:bool)->nat {
    (table::MATCH_LENGTH as nat-if key_match {0int} else {table::INSERT_SIZE as int}) as nat
}

// One-based physical position mapped into the longer native vector.
pub open spec fn canonical(key_match:bool,n:int)->int {
    n+if !key_match && n>table::INSERT_AFTER {table::INSERT_SIZE as int} else {0int}
}
pub open spec fn at(key_match:bool,n:int,pc:u64)->bool {
    &&& 0<n<=length(key_match)
    &&& if table::single(pc)>0 {table::single(pc)==canonical(key_match,n)}
        else {table::repeated(pc).contains(canonical(key_match,n))}
}
pub open spec fn position(key_match:bool,pc:u64)->int {
    let k=table::single(pc);
    k-if !key_match && k>table::INSERT_AFTER {table::INSERT_SIZE as int} else {0int}
}
pub proof fn unique(key_match:bool,n:int,pc:u64)
    requires at(key_match,n,pc),table::single(pc)>0,
    ensures n==position(key_match,pc),
{}

// Preserve all included instructions on this thread, regardless of component or callee.
pub open spec fn events(reg:Registry,r:Seq<Run>,t:Task,pcs:Seq<Seq<u64>>)->Seq<u64>
    decreases r.len() {
    if r.len()==0 {Seq::empty()} else {
        let x=r.last(); let p=events(reg,r.drop_last(),t,pcs.drop_last());
        if included(reg,x) && x.task==t {p+pcs.last()} else {p}
    }
}
pub open spec fn outside(reg:Registry,r:Seq<Run>,t:Task,part:Option<Component>)->nat
    decreases r.len() {
    if r.len()==0 {0} else {
        let x=r.last();
        outside(reg,r.drop_last(),t,part)+if included(reg,x) && x.task!=t &&
            (part.is_none() || part==Some(x.component)) {x.n} else {0}
    }
}
// Count any separately charged on-thread component other than the known entry caller.
pub open spec fn additional(reg:Registry,r:Seq<Run>,t:Task)->nat decreases r.len() {
    if r.len()==0 {0} else {
        let x=r.last();
        additional(reg,r.drop_last(),t)+if included(reg,x) && x.task==t &&
            !(x.component is AuthenticatedEntry || x.component is Residual) {x.n} else {0}
    }
}
pub proof fn split(reg:Registry,r:Seq<Run>,t:Task,pcs:Seq<Seq<u64>>)
    requires reg(t) is Client,client_rows(reg,r,t,pcs),
    ensures amount(reg,r,None)==events(reg,r,t,pcs).len()+outside(reg,r,t,None),
        amount(reg,r,Some(Component::Residual))+amount(reg,r,Some(Component::AuthenticatedEntry))
            +additional(reg,r,t)==events(reg,r,t,pcs).len()+outside(reg,r,t,Some(Component::Residual)),
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last(); let b=pcs.drop_last();
        assert forall|i:int| 0<=i<a.len() implies (#[trigger] a[i])==r[i] && b[i]==pcs[i] by {}
        split(reg,a,t,b);
        assert(r[r.len()-1]==r.last() && pcs[r.len()-1]==pcs.last());
    }
}

pub open spec fn raw(reg:Registry,v:Capture)->Seq<u64> {
    let t=v.client.unwrap();
    events(reg,v.runs,t.thread,t.pcs)
}
// The starting offset is public or justified by the preceding cut. Check each
// actual RIP at its own ordinal. No target length or terminal count is input.
pub open spec fn accepted(reg:Registry,v:Capture,key_match:bool,begin:nat)->bool {
    let t=v.client.unwrap(); let pcs=raw(reg,v);
    &&& v.client.is_some() && reg(t.thread) is Client && client_rows(reg,v.runs,t.thread,t.pcs)
    &&& begin<=length(key_match)
    &&& forall|j:int| 0<=j<pcs.len() ==> at(key_match,begin+j+1,#[trigger] pcs[j])
}

pub proof fn stopped(reg:Registry,v:Capture,key_match:bool,begin:nat,site:u64)
    requires accepted(reg,v,key_match,begin),raw(reg,v).len()>0,raw(reg,v).last()==site,
        table::single(site)>0,
    ensures ({
        let t=v.client.unwrap().thread;
        let end=position(key_match,site);
        &&& begin+raw(reg,v).len()==end
        &&& amount(reg,v.runs,None)==end-begin+outside(reg,v.runs,t,None)
        &&& amount(reg,v.runs,Some(Component::Residual))+amount(reg,v.runs,Some(Component::AuthenticatedEntry))
            +additional(reg,v.runs,t)==end-begin+outside(reg,v.runs,t,Some(Component::Residual))
    }),
{
    let t=v.client.unwrap(); let pcs=raw(reg,v);
    assert(pcs[pcs.len()-1]==site);
    unique(key_match,(begin+pcs.len()) as int,site);
    split(reg,v.runs,t.thread,t.pcs);
}

// Two unique sampled endpoints determine an interior slice, even when its
// starting offset is supplied only as an existential alignment witness.
pub proof fn interior(reg:Registry,v:Capture,key_match:bool,first:u64,last:u64)
    requires exists|begin:nat| #[trigger] accepted(reg,v,key_match,begin),
        raw(reg,v).len()>0, raw(reg,v).first()==first,raw(reg,v).last()==last,
        table::single(first)>0,table::single(last)>0,
    ensures amount(reg,v.runs,None)==outside(reg,v.runs,v.client.unwrap().thread,None)
        +position(key_match,last)-position(key_match,first)+1,
{
    let begin=choose|begin:nat| #[trigger] accepted(reg,v,key_match,begin);
    assert(raw(reg,v)[0]==first);
    unique(key_match,begin as int+1,first);
    stopped(reg,v,key_match,begin,last);
}

// A common observed anchor aligns two checked cuts. After the allocator
// insertion, the native offset on the key-match route exceeds the miss by 14.
pub proof fn paired_cuts(a:Registry,v:Capture,m:bool,start:nat,b:Registry,w:Capture,n:bool,other:nat,pc:u64)
    requires accepted(a,v,m,start),accepted(b,w,n,other),table::single(pc)>0,
        raw(a,v).len()>0,raw(b,w).len()>0,raw(a,v).last()==pc,raw(b,w).last()==pc,
    ensures ({
        let left=start+raw(a,v).len();let right=other+raw(b,w).len();
        &&& (m==n || table::single(pc)<=table::INSERT_AFTER) ==> left==right
        &&& (m && !n && table::single(pc)>table::INSERT_AFTER) ==> left==right+14
    }),
{
    stopped(a,v,m,start,pc);stopped(b,w,n,other,pc);
}

pub proof fn complete(reg:Registry,v:Capture,key_match:bool)
    requires accepted(reg,v,key_match,0),raw(reg,v).len()>0,raw(reg,v).last()==table::LAST,
    ensures ({
        let t=v.client.unwrap().thread;let n=if key_match {1845nat} else {1831nat};
        &&& raw(reg,v).len()==n
        &&& amount(reg,v.runs,None)==n+outside(reg,v.runs,t,None)
        &&& amount(reg,v.runs,Some(Component::Residual))+amount(reg,v.runs,Some(Component::AuthenticatedEntry))
            +additional(reg,v.runs,t)==n+outside(reg,v.runs,t,Some(Component::Residual))
    }),
{
    table::terminal();
    stopped(reg,v,key_match,0,table::LAST);
}

pub proof fn caller_split(reg:Registry,v:Capture,key_match:bool,w:entry::Window)
    requires accepted(reg,v,key_match,0),raw(reg,v).len()>0,raw(reg,v).last()==table::LAST,
        entry_window(reg,v),v.cut.entry==Some(w),w.begin==0,w.end==entry::total(w.input),
        entry::width(w.input)==12,!entry::same_second(w.input),
    ensures ({
        let t=v.client.unwrap().thread;let helpers=if key_match {1572nat} else {1558nat};
        let residual=amount(reg,v.runs,Some(Component::Residual));
        let rest=outside(reg,v.runs,t,Some(Component::Residual));
        &&& residual+additional(reg,v.runs,t)==helpers+rest
        &&& residual<=helpers+rest
        &&& additional(reg,v.runs,t)==0 ==> residual==helpers+rest
    }),
{
    complete(reg,v,key_match);entry_retirement(reg,v);
}
}
