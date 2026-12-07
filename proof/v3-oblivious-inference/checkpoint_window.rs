//! Completed and interrupted physical checkpoint worker construction. Its prefix
//! starts on the release wait's caller continuation at 0xa79577.
#[path="clone_interleaving.rs"]
pub mod birth;
use super::{amount,authenticated as auth,client_rows,Capture,Registry};
#[path="checkpoint_fresh.rs"]
pub mod fresh;
#[path="checkpoint_pc_table.rs"]
pub mod table;
use vstd::prelude::*;

verus! {

pub struct Class {pub key_match:bool,pub lookup:bool}
pub open spec fn length(c:Class)->nat {
    (4076int-if c.key_match {0int} else {14int}-if c.lookup {14int} else {0int}) as nat
}
pub open spec fn terminal(c:Class)->u64 {if c.lookup {0xd4429f} else {0xd44222}}
pub open spec fn keep(c:Class,n:int)->bool {
    &&& 0<n<=4081
    &&& c.key_match || n<=1125 || n>1139
    &&& if c.lookup {n<=4057 || n>4076} else {n<=4076}
}
pub open spec fn local(c:Class,n:int)->int {
    n-if !c.key_match && n>1139 {14int} else {0int}-if c.lookup && n>4076 {19int} else {0int}
}
pub open spec fn project(c:Class,p:Seq<int>)->Seq<int> decreases p.len() {
    if p.len()==0 {Seq::empty()} else {
        let earlier=project(c,p.drop_last());
        if keep(c,p.last()) {earlier.push(local(c,p.last()))} else {earlier}
    }
}
pub open spec fn positions(c:Class,pc:u64)->Seq<int> {project(c,table::positions(pc))}
pub open spec fn visits(r:Seq<u64>,pc:u64)->nat decreases r.len() {
    if r.len()==0 {0} else {visits(r.drop_last(),pc)+if r.last()==pc {1nat} else {0nat}}
}
pub type Sites=spec_fn(u64)->Seq<int>;
pub open spec fn visit_rank(f:Sites,r:Seq<u64>)->nat {
    if r.len()==0 {0} else {
        let site=r.last();let indices=f(site);let n=visits(r,site);
        if 0<n<=indices.len() {indices[n-1] as nat} else {0}
    }
}
// A local transition consumes the next occurrence of the actual site.
// Its assigned native ordinal must immediately follow the prior event.
pub open spec fn visit_order(f:Sites,limit:nat,r:Seq<u64>)->bool decreases r.len() {
    if r.len()==0 {true} else {
        let pc=r.last();let n=visits(r,pc);
        &&& visit_order(f,limit,r.drop_last())
        &&& 0<n<=f(pc).len() && 0<f(pc)[n-1]<=limit
        &&& visit_rank(f,r)==visit_rank(f,r.drop_last())+1
    }
}
pub proof fn visit_ledger(f:Sites,limit:nat,r:Seq<u64>)
    requires visit_order(f,limit,r),
    ensures r.len()==visit_rank(f,r),visit_rank(f,r)<=limit,
        r.len()>0 ==> f(r.last()).contains(visit_rank(f,r) as int),
    decreases r.len(),
{
    if r.len()>0 {
        visit_ledger(f,limit,r.drop_last());
        let pc=r.last(); let n=visits(r,pc);
        assert(f(pc)[n-1]==visit_rank(f,r) as int);
    }
}
pub open spec fn rank(c:Class,r:Seq<u64>)->nat {visit_rank(|pc:u64|positions(c,pc),r)}
pub open spec fn ordered(c:Class,r:Seq<u64>)->bool {visit_order(|pc:u64|positions(c,pc),length(c),r)}
pub open spec fn accepted(reg:Registry,v:Capture,c:Class)->bool {
    let t=v.client.unwrap();
    &&& v.client.is_some() && reg(t.thread) is Client && client_rows(reg,v.runs,t.thread,t.pcs)
    &&& ordered(c,auth::raw(reg,v))
}
pub open spec fn progress(reg:Registry,v:Capture,c:Class)->nat {rank(c,auth::raw(reg,v))}
pub proof fn ledger(c:Class,r:Seq<u64>)
    requires ordered(c,r),
    ensures r.len()==rank(c,r),rank(c,r)<=length(c),
        r.len()>0 ==> positions(c,r.last()).contains(rank(c,r) as int),
{
    visit_ledger(|pc:u64|positions(c,pc),length(c),r);
}
pub proof fn physical(reg:Registry,v:Capture,c:Class)
    requires accepted(reg,v,c),
    ensures amount(reg,v.runs,None)==progress(reg,v,c)+auth::outside(reg,v.runs,v.client.unwrap().thread,None),
        progress(reg,v,c)==auth::raw(reg,v).len(),progress(reg,v,c)<=length(c),
        progress(reg,v,c)>0 ==> positions(c,auth::raw(reg,v).last()).contains(progress(reg,v,c) as int),
{
    ledger(c,auth::raw(reg,v));
    let t=v.client.unwrap();auth::split(reg,v.runs,t.thread,t.pcs);
}
pub proof fn complete(reg:Registry,v:Capture,c:Class)
    requires accepted(reg,v,c),auth::raw(reg,v).len()>0,auth::raw(reg,v).last()==terminal(c),
    ensures progress(reg,v,c)==length(c),
        amount(reg,v.runs,None)==length(c)+auth::outside(reg,v.runs,v.client.unwrap().thread,None),
{
    physical(reg,v,c);
    table::landmarks();
    assert(positions(c,terminal(c)) =~= seq![length(c) as int]) by {reveal_with_fuel(project,2);}
}

// The same address can be visited at two different stop positions on *all*
// four public paths. Its visit number differentiates the two observations.
pub proof fn repeated(reg:Registry,v:Capture,c:Class)
    requires accepted(reg,v,c),auth::raw(reg,v).len()>0,auth::raw(reg,v).last()==0xdbe7d8,
    ensures ({
        let i=visits(auth::raw(reg,v),0xdbe7d8);let k=progress(reg,v,c);
        &&& i==1 || i==2
        &&& i==1 ==> k==1125
        &&& i==2 ==> k==if c.key_match {1923nat} else {1909nat}
    }),
{
    let r=auth::raw(reg,v);
    table::landmarks();
    assert(positions(c,0xdbe7d8) =~= seq![1125int,if c.key_match {1923int} else {1909int}]) by {
        reveal_with_fuel(project,3);
    }
}
pub proof fn same_visit(ra:Registry,a:Capture,rb:Registry,b:Capture,c:Class,site:u64)
    requires accepted(ra,a,c),accepted(rb,b,c),
        auth::raw(ra,a).len()>0,auth::raw(rb,b).len()>0,
        auth::raw(ra,a).last()==site,auth::raw(rb,b).last()==site,
        visits(auth::raw(ra,a),site)==visits(auth::raw(rb,b),site),
    ensures amount(ra,a.runs,None)+auth::outside(rb,b.runs,b.client.unwrap().thread,None)
        ==amount(rb,b.runs,None)+auth::outside(ra,a.runs,a.client.unwrap().thread,None),
{
    physical(ra,a,c);physical(rb,b,c);
}
}
