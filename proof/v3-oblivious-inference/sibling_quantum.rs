//! Shared public instruction grants inside the two native startup paths.
use super::{siblings, startup, table, Trace, selected, checked, prefix, others};
use crate::{instruction_count_game as game, retirement_calendar::raw, retirement_budget as budget,
    retired_epoch::{self as epoch, Registry, Role, Task, Run}};
use vstd::prelude::*;
verus! {

pub struct Cut {pub reg:Registry,pub prior:Trace,pub parent:Task,pub child:Task,pub registered:bool}

pub open spec fn pair(c:Cut)->Registry {
    |t:Task| if t==c.parent || t==c.child {Role::Client} else {Role::External}
}
pub open spec fn roster(c:Cut)->budget::Roster {
    budget::Roster{tasks:seq![c.parent,c.child],slot:|t:Task| if t==c.parent {0int} else {1int}}
}
pub open spec fn used(c:Cut,t:Task)->nat {selected(c.reg,c.prior,t).len()}
pub open spec fn native_cut(c:Cut)->bool {
    &&& c.parent!=c.child && (c.reg)(c.parent) is Client && (c.reg)(c.child) is Client
    &&& checked(c.reg,c.prior,c.parent,c.child)
    &&& prefix(selected(c.reg,c.prior,c.parent),table::parent()+siblings::dispatcher::pcs())
    &&& siblings::child_prefix(selected(c.reg,c.prior,c.child),c.registered)
}
pub open spec fn capacities(c:Cut)->Seq<nat> {
    seq![(table::parent().len()+siblings::dispatcher::pcs().len()-used(c,c.parent)) as nat,
         (table::child().len()+startup::length(c.registered)-used(c,c.child)) as nat]
}
pub open spec fn total(c:Cut)->nat {if c.registered {4855} else {4826}}

proof fn capacity(c:Cut)
    requires native_cut(c),
    ensures budget::canonical(roster(c),capacities(c)),
        budget::available(capacities(c))+used(c,c.parent)+used(c,c.child)==total(c),
{
    table::lengths();siblings::dispatcher::length();
    let child=selected(c.reg,c.prior,c.child);
    if child.len()>6 {
        crate::retired_epoch::checkpoint::visit_ledger(|pc|startup::table::sites(c.registered,pc),
            startup::length(c.registered),child.skip(6));
    }
    assert forall|i:int| 0<=i<2 implies (roster(c).slot)(#[trigger] roster(c).tasks[i])==i by {
        assert(i==0 || i==1);
    }
    reveal_with_fuel(budget::available,3);
}

proof fn subtract_other(c:Cut,r:Seq<Run>)
    requires native_cut(c),
    ensures epoch::amount(c.reg,r,None)==epoch::amount(pair(c),r,None)+others(c.reg,r,c.parent,c.child),
    decreases r.len(),
{
    if r.len()>0 {subtract_other(c,r.drop_last());}
}

pub open spec fn granted(c:Cut,r:Seq<Run>,q:nat)->bool {
    budget::checked(pair(c),roster(c),capacities(c),q,r)
}

// The public predictor sees the previous combined progress. It can remain
// ignorant of which sibling ran and how the next grant is distributed.
pub open spec fn predict(c:Cut,q:nat)->nat {
    budget::allowance(q,(total(c)-used(c,c.parent)-used(c,c.child)) as nat)
}
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,src:raw::Source<M,R,A,T>,s:game::State<M,R>,
    u:game::Request,a:A,coin:(bool,T),c:Cut,q:nat,r:Seq<Run>)
    requires native_cut(c),granted(c,r,q),({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        src(s,u,a,coin,p)==r
    }),
    ensures raw::world(z,c.reg,src)(s,u,a,coin).1.0.0==s.0.core.machine.1+
        predict(c,q)+others(c.reg,r,c.parent,c.child),
{
    capacity(c);budget::quantum(pair(c),roster(c),capacities(c),q,r);
    subtract_other(c,r);raw::observed(z,c.reg,src,s,u,a,coin);
}

// Compare the original observer's count increments while keeping every
// interleaved service, recipient and host instruction in the expression.
pub proof fn compared(a:Cut,b:Cut,x:Seq<Run>,y:Seq<Run>,q:nat)
    requires native_cut(a),native_cut(b),a.registered==b.registered,
        used(a,a.parent)+used(a,a.child)==used(b,b.parent)+used(b,b.child),
        granted(a,x,q),granted(b,y,q),
    ensures epoch::amount(a.reg,x,None)+others(b.reg,y,b.parent,b.child)
        ==epoch::amount(b.reg,y,None)+others(a.reg,x,a.parent,a.child),
{
    capacity(a);capacity(b);
    budget::interleavings(pair(a),pair(b),roster(a),roster(b),capacities(a),capacities(b),q,x,y);
    subtract_other(a,x);subtract_other(b,y);
}

// The observer can also sample a grant before either class could exhaust
// its combined work, without first identifying the public rseq configuration.
pub proof fn mixed(a:Cut,b:Cut,x:Seq<Run>,y:Seq<Run>,q:nat)
    requires native_cut(a),native_cut(b),
        used(a,a.parent)+used(a,a.child)==used(b,b.parent)+used(b,b.child),
        granted(a,x,q),granted(b,y,q),
    ensures ({
        let left=epoch::amount(a.reg,x,None)+others(b.reg,y,b.parent,b.child);
        let right=epoch::amount(b.reg,y,None)+others(a.reg,x,a.parent,a.child);
        let used=used(a,a.parent)+used(a,a.child);
        &&& left<=right+29 && right<=left+29
        &&& used+q<=4826 ==> left==right
    }),
{
    capacity(a);capacity(b);
    budget::quantum(pair(a),roster(a),capacities(a),q,x);
    budget::quantum(pair(b),roster(b),capacities(b),q,y);
    subtract_other(a,x);subtract_other(b,y);
}
}
