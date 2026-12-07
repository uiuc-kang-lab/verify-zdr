//! Interleave local CPU/ABI transitions on the measured startup write partition.
#[path="startup_write_table.rs"]
pub mod table;
use table::Owner;
use vstd::prelude::*;

verus! {

pub type Memory = spec_fn(int) -> u8;
pub type Step<L> = spec_fn(L, Memory) -> (L, Memory);
pub struct State<L> { pub parent:L, pub child:L, pub memory:Memory }

pub open spec fn owns(child:bool,a:int)->bool {
    if child {table::owner(a) is Child} else {table::owner(a) is Parent}
}
pub open spec fn visible(m:Memory,child:bool)->Memory {
    |a:int| if owns(!child,a) {0} else {m(a)}
}
pub open spec fn update(old:Memory,child:bool,w:Memory)->Memory {
    |a:int| if owns(child,a) {w(a)} else {old(a)}
}
pub open spec fn combine(old:Memory,p:Memory,c:Memory)->Memory {
    |a:int| match table::owner(a) {Owner::Parent=>p(a), Owner::Child=>c(a), Owner::ReadOnly=>old(a)}
}
pub proof fn cell(m:Memory,child:bool,w:Memory,a:int)
    ensures
        !owns(!child,a) ==> visible(m,child)(a)==m(a),
        owns(child,a) ==> update(m,child,w)(a)==w(a),
        !owns(child,a) ==> update(m,child,w)(a)==m(a),
        table::owner(a) is ReadOnly ==> visible(m,true)(a)==m(a) && visible(m,false)(a)==m(a),
{}
pub open spec fn advance<L>(s:(L,Memory),child:bool,f:Step<L>)->(L,Memory) {
    let out=f(s.0,visible(s.1,child));
    (out.0,update(s.1,child,out.1))
}
pub open spec fn joint<L>(s:State<L>,q:Seq<(bool,Step<L>)>)->State<L> decreases q.len() {
    if q.len()==0 {s} else {
        let prev=joint(s,q.drop_last());let (child,f)=q.last();
        if child {
            let v=advance((prev.child,prev.memory),true,f);
            State{parent:prev.parent,child:v.0,memory:v.1}
        } else {
            let v=advance((prev.parent,prev.memory),false,f);
            State{parent:v.0,child:prev.child,memory:v.1}
        }
    }
}
pub open spec fn project<L>(q:Seq<(bool,Step<L>)>,child:bool)->Seq<Step<L>> decreases q.len() {
    if q.len()==0 {Seq::empty()} else {
        let pre=project(q.drop_last(),child);
        if q.last().0==child {pre.push(q.last().1)} else {pre}
    }
}
pub open spec fn solo<L>(s:(L,Memory),child:bool,q:Seq<Step<L>>)->(L,Memory) decreases q.len() {
    if q.len()==0 {s} else {advance(solo(s,child,q.drop_last()),child,q.last())}
}
proof fn stable<L>(s:(L,Memory),child:bool,q:Seq<Step<L>>)
    ensures forall|a:int| !owns(child,a) ==> (#[trigger] solo(s,child,q).1)(a)==s.1(a),
    decreases q.len(),
{
    if q.len()>0 {stable(s,child,q.drop_last());}
}
pub proof fn split<L>(s:State<L>,q:Seq<(bool,Step<L>)>)
    ensures ({
        let p=solo((s.parent,s.memory),false,project(q,false));
        let c=solo((s.child,s.memory),true,project(q,true));
        let actual=joint(s,q);
        &&& actual.parent==p.0 && actual.child==c.0
        &&& actual.memory==combine(s.memory,p.1,c.1)
        &&& q.len()==project(q,false).len()+project(q,true).len()
    }),
    decreases q.len(),
{
    if q.len()==0 {assert(s.memory =~= combine(s.memory,s.memory,s.memory));}
    else {
        let pre=q.drop_last();split(s,pre);
        let p=solo((s.parent,s.memory),false,project(pre,false));
        let c=solo((s.child,s.memory),true,project(pre,true));
        stable((s.parent,s.memory),false,project(pre,false));
        stable((s.child,s.memory),true,project(pre,true));
        let last=q.last().0;
        assert(project(q,last).drop_last() =~= project(pre,last));
        let actual=joint(s,pre);
        assert(visible(actual.memory,true) =~= visible(c.1,true));
        assert(visible(actual.memory,false) =~= visible(p.1,false));
        assert(joint(s,q).memory =~= combine(s.memory,
            solo((s.parent,s.memory),false,project(q,false)).1,
            solo((s.child,s.memory),true,project(q,true)).1));
    }
}
// A concrete local ISA/ABI step obeys its read set if any two memories agreeing
// on accessible bytes give the same local result and the same owned writes.
pub open spec fn compatible<L>(l:L,m:Memory,child:bool,f:Step<L>)->bool {
    &&& forall|a:int| !owns(child,a) ==> (#[trigger] f(l,m).1)(a)==m(a)
    &&& forall|other:Memory| visible(other,child)==visible(m,child) ==> (#[trigger] f(l,other)).0==f(l,m).0
    &&& forall|other:Memory,a:int| visible(other,child)==visible(m,child) && owns(child,a)
        ==> (#[trigger] (f(l,other).1)(a))==f(l,m).1(a)
}
pub open spec fn full<L>(s:State<L>,q:Seq<(bool,Step<L>)>)->State<L> decreases q.len() {
    if q.len()==0 {s} else {
        let prev=full(s,q.drop_last());let (child,f)=q.last();
        let out=f(if child {prev.child} else {prev.parent},prev.memory);
        State{parent:if child {prev.parent} else {out.0},
              child:if child {out.0} else {prev.child},memory:out.1}
    }
}
pub open spec fn qualifies<L>(s:State<L>,q:Seq<(bool,Step<L>)>)->bool decreases q.len() {
    if q.len()==0 {true} else {
        let pre=q.drop_last();let prev=full(s,pre);let (c,f)=q.last();
        qualifies(s,pre) && compatible(if c {prev.child} else {prev.parent},prev.memory,c,f)
    }
}
pub proof fn faithful<L>(s:State<L>,q:Seq<(bool,Step<L>)>)
    requires qualifies(s,q),
    ensures full(s,q)==joint(s,q),
    decreases q.len(),
{
    if q.len()>0 {
        let pre=q.drop_last();faithful(s,pre);
        let prev=full(s,pre);let (c,f)=q.last();let l=if c {prev.child} else {prev.parent};
        let v=visible(prev.memory,c);
        assert(visible(v,c) =~= visible(prev.memory,c));
        assert(f(l,prev.memory).1 =~= update(prev.memory,c,f(l,v).1));
    }
}
pub proof fn rescheduled<L>(s:State<L>,a:Seq<(bool,Step<L>)>,b:Seq<(bool,Step<L>)>)
    requires project(a,false)==project(b,false),project(a,true)==project(b,true),
    ensures joint(s,a)==joint(s,b), a.len()==b.len(),
{
    split(s,a);split(s,b);
}
pub proof fn full_rescheduled<L>(s:State<L>,a:Seq<(bool,Step<L>)>,b:Seq<(bool,Step<L>)>)
    requires qualifies(s,a),qualifies(s,b),
        project(a,false)==project(b,false),project(a,true)==project(b,true),
    ensures full(s,a)==full(s,b),a.len()==b.len(),
{
    faithful(s,a);faithful(s,b);rescheduled(s,a,b);
}
}
