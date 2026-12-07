//! Price concurrent host and guest work with one residual instruction grant.
use super::*;
use vstd::prelude::*;
verus! {
pub struct Grant {pub roster:budget::Roster,pub capacity:Seq<nat>,pub quantum:nat}
pub open spec fn registry(c:sweeps::Capture)->ep::Registry {
    scope::registry(c.d,c.h,|_:ep::Task|scope::GuestRole::Recipient)
}
// Preserve the order, task lifetime, privilege and size of every other positive row,
// including work by this same worker outside its named generator invocation.
pub open spec fn residual(inv:ep::Invocation,r:Seq<Run>)->Seq<Run> decreases r.len() {
    if r.len()==0 {seq![]} else {
        let pre=residual(inv,r.drop_last());let x=r.last();
        if cut::selected(inv,x) || x.n==0 {pre} else {pre.push(x)}
    }
}
pub open spec fn price(g:Grant)->nat {
    budget::allowance(g.quantum,budget::available(g.capacity))
}
pub open spec fn accepted(c:sweeps::Capture,inv:ep::Invocation,g:Grant)->bool {
    let r=c.runs.subrange(c.begin,c.end);
    budget::canonical(g.roster,g.capacity) &&
        budget::checked(registry(c),g.roster,g.capacity,g.quantum,residual(inv,r))
}
proof fn partition(c:sweeps::Capture,inv:ep::Invocation,r:Seq<Run>)
    requires scope::separated(c.d),inv.task.domain==c.d.service,
    ensures ep::amount(registry(c),r,None)+cut::remaining(c.d.service,inv,r)
        ==pmu::domain(c.d.service,r)+ep::amount(registry(c),residual(inv,r),None),
    decreases r.len(),
{
    if r.len()>0 {
        let pre=r.drop_last();let x=r.last();
        partition(c,inv,pre);
        if !cut::selected(inv,x) && x.n!=0 {
            assert(residual(inv,r).drop_last() =~= residual(inv,pre));
            assert(residual(inv,r).last()==x);
        }
    }
}
pub proof fn charge(c:sweeps::Capture,inv:ep::Invocation,g:Grant)
    requires scope::separated(c.d),0<=c.begin<=c.end<=c.runs.len(),
        scope::resolved(c.d,c.h,c.runs.subrange(c.begin,c.end)),
        inv.task.domain==c.d.service,accepted(c,inv,g),
    ensures ({
        let r=c.runs.subrange(c.begin,c.end);
        &&& sweeps::total(c).is_some()
        &&& sweeps::total(c).unwrap()+cut::remaining(c.d.service,inv,r)
            ==pmu::domain(c.d.service,r)+price(g)
    }),
{
    let r=c.runs.subrange(c.begin,c.end);
    partition(c,inv,r);
    scope::whole_cut(c.d,c.h,|_:ep::Task|scope::GuestRole::Recipient,r);
    budget::quantum(registry(c),g.roster,g.capacity,g.quantum,residual(inv,r));
}
pub open spec fn idle()->Grant {
    Grant{roster:budget::Roster{tasks:seq![],slot:|_:ep::Task|0int},capacity:seq![],quantum:0}
}
proof fn unpaid(reg:ep::Registry,inv:ep::Invocation,r:Seq<Run>)
    requires forall|i:int| 0<=i<r.len() ==> !ep::included(reg,#[trigger] r[i]) || r[i].n==0 || cut::selected(inv,r[i]),
    ensures forall|i:int| 0<=i<residual(inv,r).len() ==> !ep::included(reg,#[trigger] residual(inv,r)[i]),
    decreases r.len(),
{
    if r.len()>0 {
        let pre=r.drop_last();let x=r.last();let z=residual(inv,pre);
        assert forall|i:int| 0<=i<pre.len() implies (#[trigger] pre[i])==r[i] by {}
        unpaid(reg,inv,pre);assert(x==r[r.len()-1]);
        if !cut::selected(inv,x) && x.n!=0 {
            assert forall|i:int| 0<=i<z.push(x).len() implies !ep::included(reg,#[trigger] z.push(x)[i]) by {
                if i<z.len() {assert(z.push(x)[i]==z[i]);}
            }
        }
    }
}
proof fn empty_budget(reg:ep::Registry,r:Seq<Run>)
    requires forall|i:int| 0<=i<r.len() ==> !ep::included(reg,#[trigger] r[i]),
    ensures budget::checked(reg,idle().roster,seq![],0,r),
    decreases r.len(),
{
    if r.len()>0 {
        assert forall|i:int| 0<=i<r.skip(1).len() implies (#[trigger] r.skip(1)[i])==r[i+1] by {}
        assert(!ep::included(reg,r.first()));empty_budget(reg,r.skip(1));
    }
}
// A stop anywhere in a purely generating interval needs neither a terminal
// signature nor an enforced quota. Kernel and external work may interleave.
pub open spec fn alone(c:sweeps::Capture,inv:ep::Invocation)->bool {
    let r=c.runs.subrange(c.begin,c.end);
    forall|i:int| 0<=i<r.len() ==> !ep::included(registry(c),#[trigger] r[i]) ||
        r[i].n==0 || cut::selected(inv,r[i])
}
pub proof fn pure(c:sweeps::Capture,inv:ep::Invocation)
    requires alone(c,inv),
    ensures accepted(c,inv,idle()),price(idle())==0,
{
    let r=c.runs.subrange(c.begin,c.end);unpaid(registry(c),inv,r);
    empty_budget(registry(c),residual(inv,r));
}

}
