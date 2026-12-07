//! Split the two native session-copy invocations out of the residual on the
//! authenticated client's thread, without changing the public counting game.
use super::{amount,client_rows,entry_retirement,entry_window,included,Capture,Component,Registry,Run,Task};
use crate::instruction_count_game::entry;
#[path="entry_copy_table.rs"]
pub mod table;
use vstd::prelude::*;
verus! {
pub open spec fn copy_run(reg:Registry,x:Run,t:Task)->bool {
    included(reg,x) && x.task==t && x.component is Residual
        && (x.helper_return==Some(0xa79edc) || x.helper_return==Some(0xa7a017))
}
pub open spec fn selected(reg:Registry,x:Run,t:Task)->bool {
    (included(reg,x) && x.component is AuthenticatedEntry) || copy_run(reg,x,t)
}
// Preserve the dynamic return-site tag for each copied PC. A glibc address
// alone cannot distinguish the two invocations of the same selected IFUNC.
pub open spec fn tag(pcs:Seq<u64>,ret:Option<u64>)->Seq<(u64,Option<u64>)> {
    Seq::new(pcs.len(),|i:int|(pcs[i],ret))
}
pub open spec fn sequence(p:entry::Public,imp:u64)->Seq<(u64,Option<u64>)> {
    let e=entry::program(p);
    let b=e.len() as int-6;
    tag(e.take(8),None)+tag(table::pcs(imp,false),Some(0xa79edc))
        +tag(e.subrange(8,b),None)+tag(table::pcs(imp,true),Some(0xa7a017))
        +tag(e.skip(b),None)
}
pub open spec fn events(reg:Registry,r:Seq<Run>,t:Task,pcs:Seq<Seq<u64>>)->Seq<(u64,Option<u64>)>
    decreases r.len() {
    if r.len()==0 {Seq::empty()} else {
        let x=r.last();
        let pre=events(reg,r.drop_last(),t,pcs.drop_last());
        if selected(reg,x,t) {pre+tag(pcs.last(),if copy_run(reg,x,t) {x.helper_return} else {None})}
        else {pre}
    }
}
pub open spec fn remaining(reg:Registry,r:Seq<Run>,t:Task)->nat decreases r.len() {
    if r.len()==0 {0} else {
        let x=r.last();
        remaining(reg,r.drop_last(),t)+if included(reg,x) && x.component is Residual && !copy_run(reg,x,t) {x.n} else {0}
    }
}
pub proof fn split(reg:Registry,r:Seq<Run>,t:Task,pcs:Seq<Seq<u64>>)
    requires client_rows(reg,r,t,pcs),reg(t) is Client,
    ensures amount(reg,r,Some(Component::AuthenticatedEntry))+amount(reg,r,Some(Component::Residual))
        ==events(reg,r,t,pcs).len()+remaining(reg,r,t),
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();let b=pcs.drop_last();
        assert forall|i:int| 0<=i<a.len() implies (#[trigger] a[i])==r[i] && b[i]==pcs[i] by {}
        split(reg,a,t,b);
        assert(r[r.len()-1]==r.last() && pcs[r.len()-1]==pcs.last());
    }
}
pub proof fn extent(p:entry::Public,imp:u64)
    requires 10<=entry::width(p)<=20,
    ensures sequence(p,imp).len()==entry::total(p)+table::pair_count(imp),
{
    entry::extent(p);table::lengths(imp);
}
pub proof fn prefix(reg:Registry,v:Capture,w:entry::Window,imp:u64,k:nat)
    requires entry_window(reg,v),v.cut.entry==Some(w),table::known(imp),
        k<=sequence(w.input,imp).len(),
        events(reg,v.runs,v.client.unwrap().thread,v.client.unwrap().pcs)==sequence(w.input,imp).take(k as int),
    ensures amount(reg,v.runs,Some(Component::AuthenticatedEntry))+amount(reg,v.runs,Some(Component::Residual))
        ==k+remaining(reg,v.runs,v.client.unwrap().thread),
{
    let t=v.client.unwrap();
    split(reg,v.runs,t.thread,t.pcs);
}
// Offsets are one-based because the witness is the last retired instruction.
pub open spec fn offsets(imp:u64,second:bool,pc:u64)->ISet<int> {
    ISet::new(|n:int| 0<n<=table::pcs(imp,second).len() && table::pcs(imp,second)[n-1]==pc)
}
// If the last retired copy instruction carries a verified call-frame return,
// it belongs to this interval of progress even when its RIP appears in a loop.
pub proof fn inside_copy(p:entry::Public,imp:u64,k:nat,second:bool)
    requires 10<=entry::width(p)<=20,0<k<=sequence(p,imp).len(),
        sequence(p,imp)[k-1].1==Some(if second {0xa7a017u64} else {0xa79edcu64}),
    ensures ({
        let a=table::pcs(imp,false).len();
        let b=entry::total(p)-6+a;
        let base=if second {b} else {8int};
        &&& base<k<=base+table::pcs(imp,second).len()
        &&& offsets(imp,second,sequence(p,imp)[k-1].0).contains(k-base)
    }),
{
    entry::extent(p);
    let e=entry::program(p);
    let offset=e.len() as int-6;
    let x=tag(e.take(8),None);
    let y=tag(table::pcs(imp,false),Some(0xa79edc));
    let z=tag(e.subrange(8,offset),None);
    let u=tag(table::pcs(imp,true),Some(0xa7a017));
    let v=tag(e.skip(offset),None);
    let i=k-1;
    if i<x.len() {assert(sequence(p,imp)[i]==x[i]);}
    else if i<(x+y).len() {assert(sequence(p,imp)[i]==y[i-x.len()]);}
    else if i<(x+y+z).len() {assert(sequence(p,imp)[i]==z[i-(x+y).len()]);}
    else if i<(x+y+z+u).len() {assert(sequence(p,imp)[i]==u[i-(x+y+z).len()]);}
    else {assert(sequence(p,imp)[i]==v[i-(x+y+z+u).len()]);}
}
pub proof fn observed_copy(reg:Registry,v:Capture,w:entry::Window,imp:u64,second:bool)
    requires entry_window(reg,v),v.cut.entry==Some(w),table::known(imp),
        ({
            let t=v.client.unwrap();
            let pcs=events(reg,v.runs,t.thread,t.pcs);
            let seq=sequence(w.input,imp);
            &&& 0<pcs.len()<=seq.len() && pcs==seq.take(pcs.len() as int)
            &&& pcs.last().1==Some(if second {0xa7a017u64} else {0xa79edcu64})
        }),
    ensures ({
        let t=v.client.unwrap();
        let subtotal=amount(reg,v.runs,Some(Component::AuthenticatedEntry))
            +amount(reg,v.runs,Some(Component::Residual))-remaining(reg,v.runs,t.thread);
        let base=if second {entry::total(w.input)-6+table::pcs(imp,false).len()} else {8int};
        &&& base<subtotal<=base+table::pcs(imp,second).len()
        &&& offsets(imp,second,events(reg,v.runs,t.thread,t.pcs).last().0).contains(subtotal-base)
    }),
{
    let t=v.client.unwrap();
    let pcs=events(reg,v.runs,t.thread,t.pcs);
    let k=pcs.len();
    prefix(reg,v,w,imp,k);
    assert(pcs.last()==sequence(w.input,imp)[k-1]);
    inside_copy(w.input,imp,k,second);
}
pub proof fn complete(reg:Registry,v:Capture,w:entry::Window,imp:u64)
    requires entry_window(reg,v),v.cut.entry==Some(w),table::known(imp),
        w.begin==0,w.end==entry::total(w.input),
        events(reg,v.runs,v.client.unwrap().thread,v.client.unwrap().pcs)==sequence(w.input,imp),
    ensures amount(reg,v.runs,Some(Component::Residual))==
        remaining(reg,v.runs,v.client.unwrap().thread)+table::pair_count(imp),
{
    let t=v.client.unwrap();
    split(reg,v.runs,t.thread,t.pcs);
    entry_retirement(reg,v);extent(w.input,imp);
}
pub proof fn input_boundary(profile:crate::sidecar_instruction_count::Profile,reg:Registry,v:Capture,
    e:entry::Window,w:crate::instruction_count_game::genuine::Window,imp:u64,returned:bool)
    requires super::matches_windows(profile,reg,v),v.cut.entry==Some(e),table::known(imp),
        e.begin==0,e.end==entry::total(e.input),
        super::at_input_read(reg,v,w,crate::instruction_count_game::preload::Mode::Single,returned),
        events(reg,v.runs,v.client.unwrap().thread,v.client.unwrap().pcs)==sequence(e.input,imp),
    ensures amount(reg,v.runs,Some(Component::AuthenticatedEntry))+amount(reg,v.runs,Some(Component::Residual))
        +amount(reg,v.runs,Some(Component::GenuineRequest))+amount(reg,v.runs,Some(Component::Tokenizer))
        ==remaining(reg,v.runs,v.client.unwrap().thread)+entry::total(e.input)+table::pair_count(imp)
            +if returned {152nat} else {92nat},
{
    complete(reg,v,e,imp);
    super::authenticated_input_boundary(profile,reg,v,w,e,returned);
}

}
