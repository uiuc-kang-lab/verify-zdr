//! Immediate parent and child user-mode projections after successful clone3.
use crate::{instruction_count_game as game, retired_epoch::{self as epoch, authenticated as auth,
    Registry,Run,Task}, retirement_calendar::raw};
#[path="clone_pc_table.rs"]
pub mod table;
#[path="child_start_window.rs"]
pub mod startup;
#[path="worker_altstack_window.rs"]
pub mod altstack;
#[path="sibling_window.rs"]
pub mod siblings;
#[path="sibling_quantum.rs"]
pub mod quantum;
#[path="notification_birth.rs"]
pub mod notification;
#[path="startup_memory.rs"]
pub mod memory;
use vstd::prelude::*;

verus! {

pub struct Trace {pub runs:Seq<Run>,pub pcs:Seq<Seq<u64>>}
// A faithful kernel creation event between the two run segments binds the
// successful parent result to the new lifetime, including when TIDs are reused.
pub struct Creation {pub creator:Task,pub child:Task,pub result_tid:nat,pub syscall:u64,pub rip:u64}
pub open spec fn selected(reg:Registry,x:Trace,t:Task)->Seq<u64> {auth::events(reg,x.runs,t,x.pcs)}
pub open spec fn checked(reg:Registry,x:Trace,p:Task,c:Task)->bool {
    x.runs.len()==x.pcs.len() && forall|i:int| 0<=i<x.runs.len() ==> {
        let r=#[trigger] x.runs[i];
        epoch::included(reg,r) && (r.task==p || r.task==c) ==> x.pcs[i].len()==r.n
    }
}
pub open spec fn others(reg:Registry,r:Seq<Run>,p:Task,c:Task)->nat decreases r.len() {
    if r.len()==0 {0} else {
        let x=r.last();
        others(reg,r.drop_last(),p,c)+if epoch::included(reg,x) && x.task!=p && x.task!=c {x.n} else {0}
    }
}
proof fn partition(reg:Registry,x:Trace,p:Task,c:Task)
    requires p!=c,checked(reg,x,p,c),
    ensures epoch::amount(reg,x.runs,None)==selected(reg,x,p).len()+selected(reg,x,c).len()+others(reg,x.runs,p,c),
    decreases x.runs.len(),
{
    if x.runs.len()>0 {
        let pre=Trace{runs:x.runs.drop_last(),pcs:x.pcs.drop_last()};
        assert forall|i:int| 0<=i<pre.runs.len() implies #[trigger] pre.runs[i]==x.runs[i] && pre.pcs[i]==x.pcs[i] by {}
        assert(x.runs.last()==x.runs[x.runs.len()-1] && x.pcs.last()==x.pcs[x.pcs.len()-1]);
        partition(reg,pre,p,c);
    }
}
pub open spec fn prefix(x:Seq<u64>,all:Seq<u64>)->bool {x.len()<=all.len() && x==all.take(x.len() as int)}
pub open spec fn supported(reg:Registry,pre:Trace,post:Trace,p:Task,c:Task,birth:Creation)->bool {
    &&& birth.creator==p && birth.child==c && birth.result_tid==c.tid && birth.result_tid>0
    &&& birth.syscall==435 && birth.rip==0xdeb867
    &&& p!=c && p.domain==c.domain && p.birth<c.birth && reg(p) is Client && reg(c) is Client
    &&& checked(reg,pre,p,c) && checked(reg,post,p,c)
    &&& selected(reg,pre,p)==table::birth() && selected(reg,pre,c).len()==0
    &&& prefix(selected(reg,post,p),table::parent()) && prefix(selected(reg,post,c),table::child())
}

pub proof fn fork_amount(reg:Registry,pre:Trace,post:Trace,p:Task,c:Task,birth:Creation)
    requires supported(reg,pre,post,p,c,birth),
    ensures epoch::amount(reg,pre.runs+post.runs,None)==1002+selected(reg,post,p).len()
        +selected(reg,post,c).len()+others(reg,pre.runs,p,c)+others(reg,post.runs,p,c),
        selected(reg,post,p).len()<=34,selected(reg,post,c).len()<=6,
{
    table::lengths();
    partition(reg,pre,p,c);partition(reg,post,p,c);
    epoch::joined(reg,pre.runs,post.runs,None);
}

// This cut can occur as soon as clone3 succeeds, before either task is
// scheduled again. A run on a third task always retains its own charge.
pub proof fn stopped<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),pre:Trace,post:Trace,p:Task,c:Task,birth:Creation)
    requires supported(reg,pre,post,p,c,birth),({
        let planned=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        src(s,u,a,coin,planned)==pre.runs+post.runs
    }),
    ensures ({
        let n=selected(reg,post,p).len();let m=selected(reg,post,c).len();
        let x=raw::world(z,reg,src)(s,u,a,coin);
        &&& n<=34 && m<=6
        &&& x.1.0.0==s.0.core.machine.1+1002+n+m+others(reg,pre.runs,p,c)+others(reg,post.runs,p,c)
    }),
{
    fork_amount(reg,pre,post,p,c,birth);
    raw::observed(z,reg,src,s,u,a,coin);
}

// Memory consists of shared architectural data bytes. A local instruction
// transition takes only that task's registers and projected memory. The
// native replay checks that every actual load/store lies in its partition.
// Kernel actions, signals, instruction fetch and later instructions have their
// own semantics outside the two short userspace suffixes.
pub type Memory=spec_fn(int)->u8;
pub type Step<L>=spec_fn(L,Memory)->(L,Memory);
pub open spec fn child_byte(a:int)->bool {table::CHILD_WORD<=a<table::CHILD_WORD+8}
pub open spec fn view(m:Memory,child:bool)->Memory {
    |a:int| if child_byte(a)==child {m(a)} else {0}
}
pub open spec fn join(parent:Memory,child:Memory)->Memory {
    |a:int| if child_byte(a) {child(a)} else {parent(a)}
}
pub struct State<L> {pub parent:L,pub child:L,pub mem:Memory}
pub open spec fn step<L>(s:State<L>,child:bool,f:Step<L>)->State<L> {
    if child {
        let v=f(s.child,view(s.mem,true));
        State{parent:s.parent,child:v.0,mem:join(s.mem,v.1)}
    } else {
        let v=f(s.parent,view(s.mem,false));
        State{parent:v.0,child:s.child,mem:join(v.1,s.mem)}
    }
}
pub open spec fn shared<L>(s:State<L>,schedule:Seq<(bool,Step<L>)>)->State<L> decreases schedule.len() {
    if schedule.len()==0 {s} else {
        let prev=shared(s,schedule.drop_last());
        step(prev,schedule.last().0,schedule.last().1)
    }
}
pub open spec fn isolated<L>(state:(L,Memory),schedule:Seq<(bool,Step<L>)>,child:bool)->(L,Memory)
    decreases schedule.len(),
{
    if schedule.len()==0 {state} else {
        let prev=isolated(state,schedule.drop_last(),child);
        if schedule.last().0==child {(schedule.last().1)(prev.0,view(prev.1,child))} else {prev}
    }
}
pub proof fn independent<L>(s:State<L>,schedule:Seq<(bool,Step<L>)>)
    ensures ({
        let state=shared(s,schedule);
        let p=isolated((s.parent,s.mem),schedule,false);let c=isolated((s.child,s.mem),schedule,true);
        &&& state.parent==p.0 && state.child==c.0 && state.mem==join(p.1,c.1)
    }),
    decreases schedule.len(),
{
    if schedule.len()==0 {assert(s.mem =~= join(s.mem,s.mem));}
    else {
        let pre=schedule.drop_last();independent(s,pre);
        let state=shared(s,pre);
        let p=isolated((s.parent,s.mem),pre,false);let c=isolated((s.child,s.mem),pre,true);
        assert(view(state.mem,true) =~= view(c.1,true));
        assert(view(state.mem,false) =~= view(p.1,false));
        let out=shared(s,schedule);
        assert(out.mem =~= join(isolated((s.parent,s.mem),schedule,false).1,
            isolated((s.child,s.mem),schedule,true).1));
    }
}
pub open spec fn projection<L>(q:Seq<(bool,Step<L>)>,child:bool)->Seq<Step<L>> decreases q.len() {
    if q.len()==0 {Seq::empty()} else {
        let pre=projection(q.drop_last(),child);
        if q.last().0==child {pre.push(q.last().1)} else {pre}
    }
}
pub open spec fn local<L>(s:(L,Memory),q:Seq<Step<L>>,child:bool)->(L,Memory) decreases q.len() {
    if q.len()==0 {s} else {
        let prev=local(s,q.drop_last(),child);
        q.last()(prev.0,view(prev.1,child))
    }
}
proof fn projected<L>(s:(L,Memory),q:Seq<(bool,Step<L>)>,child:bool)
    ensures isolated(s,q,child)==local(s,projection(q,child),child),
    decreases q.len(),
{
    if q.len()>0 {
        projected(s,q.drop_last(),child);
        if q.last().0==child {assert(projection(q,child).drop_last() =~= projection(q.drop_last(),child));}
    }
}
pub proof fn rescheduled<L>(s:State<L>,a:Seq<(bool,Step<L>)>,b:Seq<(bool,Step<L>)>)
    requires projection(a,true)==projection(b,true),projection(a,false)==projection(b,false),
    ensures shared(s,a)==shared(s,b),
{
    independent(s,a);independent(s,b);
    projected((s.parent,s.mem),a,false);projected((s.parent,s.mem),b,false);
    projected((s.child,s.mem),a,true);projected((s.child,s.mem),b,true);
}

}
