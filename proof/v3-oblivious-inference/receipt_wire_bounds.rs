//! Host milestone sweeps and signed receipt order on a single run stream.
use super::{sweeps as pmu, Reading};
use crate::{receipt_time_profile::signed,retired_epoch::Run,two_guest_retirement as scope};
use vstd::prelude::*;
verus! {

pub open spec fn prefix(d:scope::Domains,h:scope::HostTree,r:Seq<Run>,i:int)->Option<nat> {
    scope::physical(d,h,r.take(i))
}
proof fn earlier(d:scope::Domains,h:scope::HostTree,r:Seq<Run>,i:int,j:int)
    requires 0<=i<=j<=r.len(), prefix(d,h,r,j).is_some(),
    ensures prefix(d,h,r,i).is_some(),prefix(d,h,r,i).unwrap()<=prefix(d,h,r,j).unwrap(),
    decreases j-i,
{
    if i<j {
        let v=r.take(j);
        assert(v.drop_last() =~= r.take(j-1));
        reveal_with_fuel(scope::physical,2);
        earlier(d,h,r,i,j-1);
    }
}

// Both milestones use the same launch-zero reference and terminal task set.
// 'cuts' maps causal event positions to run boundaries. A kernel operation or
// several public events may occur without an intervening user retirement.
pub proof fn receipt(d:scope::Domains,h:scope::HostTree,r:Seq<Run>,terminal:Seq<Reading>,
    e:signed::Events,cuts:spec_fn(nat)->nat,lo:int,hi:int,zero:pmu::Samples,
    before:pmu::Samples,after:pmu::Samples,guest_low:nat,guest_high:nat,opening:nat)
    requires signed::accepted(e),signed::nondecreasing(cuts),
        0<=lo<=cuts(e.request_released),cuts(e.response_arrived)<=hi<=r.len(),
        ({
            let a=pmu::Capture{d,h,terminal,runs:r,begin:0,end:lo,open:zero,close:before};
            let b=pmu::Capture{d,h,terminal,runs:r,begin:0,end:hi,open:zero,close:after};
            pmu::valid(a) && pmu::valid(b) && guest_low<=pmu::guests(a) && pmu::guests(b)<=guest_high
        }),
    ensures ({
        let p=prefix(d,h,r,cuts(e.copy) as int);
        let q=prefix(d,h,r,cuts(e.qualified) as int);
        let low=guest_low+pmu::sum(super::keys(terminal),zero,before).low;
        let high=guest_high+pmu::sum(super::keys(terminal),zero,after).high;
        &&& p.is_some() && q.is_some()
        &&& low<=p.unwrap()<=q.unwrap()<=high
        &&& opening+low<=opening+p.unwrap()<=opening+q.unwrap()<=opening+high
        &&& low==high ==> opening+p.unwrap()==opening+low && opening+q.unwrap()==opening+low
    }),
{
    signed::at_cut(e,e.copy);
    assert(r.subrange(0,lo) =~= r.take(lo));
    assert(r.subrange(0,hi) =~= r.take(hi));
    pmu::physical(d,h,terminal,r,0,lo,zero,before);
    pmu::physical(d,h,terminal,r,0,hi,zero,after);
    earlier(d,h,r,cuts(e.qualified) as int,hi);
    earlier(d,h,r,cuts(e.copy) as int,cuts(e.qualified) as int);
    earlier(d,h,r,lo,cuts(e.copy) as int);
}

// One slot per actual detached-family user instruction. A priced PC is in
// exactly one of the two adjoining sender traces. Allocator and other omitted
// callees, the public frame write, and wrapper activity occupy unpriced slots.
pub open spec fn priced(rows:Seq<Option<u64>>)->Seq<u64> decreases rows.len() {
    if rows.len()==0 {seq![]} else {
        let pre=priced(rows.drop_last());
        match rows.last() {Some(pc)=>pre.push(pc),None=>pre}
    }
}
pub open spec fn unpriced(rows:Seq<Option<u64>>)->nat decreases rows.len() {
    if rows.len()==0 {0} else {unpriced(rows.drop_last())+(if rows.last().is_none() {1nat} else {0})}
}
proof fn slots(rows:Seq<Option<u64>>)
    ensures priced(rows).len()+unpriced(rows)==rows.len(),
    decreases rows.len(),
{if rows.len()>0 {slots(rows.drop_last());}}

// The first record read can already be blocked at opening. Its user-mode
// continuation cannot run until the post-opening packet is supplied.
pub proof fn sender_residual(e:signed::Events,write_entry:nat,opening:nat,lo:nat,hi:nat,
    ready:Seq<u64>,stdin:Seq<u64>,sender:Seq<u64>,prior:Seq<Option<u64>>,
    through_call:Seq<Option<u64>>,through_receipt:Seq<Option<u64>>)
    requires signed::accepted(e),opening<=write_entry<=e.request_released,
        ready.len()==17,stdin.len()==288,sender.last()==0x187a83,
        ((stdin.last()==0x18f9d9 && sender.first()==0x18e790 && sender.len()==8465) ||
         (stdin.last()==0x18fcda && sender.first()==0x18e550 && sender.len()==8326)),
        priced(prior)+priced(through_call)==ready+stdin+sender,
        priced(prior).len()<=ready.len()+stdin.len()-211,
        lo<=through_call.len()+through_receipt.len()<=hi,
    ensures ({
        let residual=unpriced(through_call)+through_receipt.len();
        let low=sender.len()+211;let high=sender.len()+305;
        &&& write_entry<e.qualified
        &&& low<=priced(through_call).len()<=high
        &&& residual+priced(through_call).len()==through_call.len()+through_receipt.len()
        &&& (if lo>=high {(lo-high) as nat} else {0nat})<=residual<=(hi-low) as nat
    }),
{
    signed::at_cut(e,e.copy);slots(through_call);
    assert((priced(prior)+priced(through_call)).len()==(ready+stdin+sender).len());
    assert((ready+stdin).len()==305);
    assert((ready+stdin+sender).len()==305+sender.len());
    assert((priced(prior)+priced(through_call)).len()==priced(prior).len()+priced(through_call).len());
    assert(priced(prior).len()<=94);
    assert(sender.len()+211<=priced(through_call).len()<=sender.len()+305);
    assert(hi>=sender.len()+211);
}
// For each retirement marked as a copy/fill provider instruction, its base
// trace slot must be empty. A repeated PC in a loop still has a distinct slot.
pub open spec fn leaf_slots(rows:Seq<Option<u64>>,leaf:Seq<bool>)->bool {
    rows.len()==leaf.len() &&
        forall|i:int| 0<=i<leaf.len() && #[trigger] leaf[i] ==> rows[i].is_none()
}
pub open spec fn leaf_count(leaf:Seq<bool>)->nat decreases leaf.len() {
    if leaf.len()==0 {0} else {leaf_count(leaf.drop_last())+if leaf.last() {1nat} else {0nat}}
}
proof fn disjoint_leaves(rows:Seq<Option<u64>>,leaf:Seq<bool>)
    requires leaf_slots(rows,leaf),
    ensures leaf_count(leaf)<=unpriced(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        assert(leaf_slots(rows.drop_last(),leaf.drop_last())) by {
            assert forall|i:int| 0<=i<leaf.drop_last().len() && #[trigger] leaf.drop_last()[i]
                implies rows.drop_last()[i].is_none() by {assert(leaf[i]);}
        }
        if leaf.last() {assert(leaf[leaf.len()-1]);assert(rows.last().is_none());}
        disjoint_leaves(rows.drop_last(),leaf.drop_last());
    }
}

pub proof fn provider_residual(rows:Seq<Option<u64>>,tail:nat,leaf:Seq<bool>,lo:nat,hi:nat,base:nat)
    requires leaf_slots(rows,leaf),base+211<=priced(rows).len()<=base+305,
        628<=leaf_count(leaf)<=661,lo<=rows.len()+tail<=hi,
    ensures ({
        let rest=(unpriced(rows)+tail-leaf_count(leaf)) as nat;
        let min=base+211+628;let max=base+305+661;
        let exact=leaf_count(leaf);
        &&& rest+priced(rows).len()+leaf_count(leaf)==rows.len()+tail
        &&& (if lo>=max {(lo-max) as nat} else {0nat})<=rest<=(hi-min) as nat
        &&& (if lo>=base+305+exact {(lo-(base+305+exact)) as nat} else {0nat})<=rest<=(hi-(base+211+exact)) as nat
    }),
{slots(rows);disjoint_leaves(rows,leaf);}
// Both callers execute the outgoing header and body-send prefix in the tail
// that starts at write entry. Other-family retirements may interleave.
pub proof fn wire_release_residual(e:signed::Events,first:nat,body:nat,
    rows:Seq<Option<u64>>,leaf:Seq<bool>,wire:Seq<Option<u64>>,later:nat,
    lo:nat,hi:nat,base:nat)
    requires signed::accepted(e),first<=body<=e.request_released,
        leaf_slots(rows,leaf),base+211<=priced(rows).len()<=base+305,
        628<=leaf_count(leaf)<=661,priced(wire).len()==93,
        lo<=rows.len()+wire.len()+later<=hi,
    ensures ({
        let rest=(unpriced(rows)-leaf_count(leaf)) as nat+unpriced(wire)+later;
        let min=base+211+628+93;let max=base+305+661+93;
        &&& body<e.qualified
        &&& rest+priced(rows).len()+leaf_count(leaf)+93==rows.len()+wire.len()+later
        &&& (if lo>=max {(lo-max) as nat} else {0nat})<=rest<=(hi-min) as nat
        &&& leaf_count(leaf)==644 ==> rest<=(hi-(base+948)) as nat
    }),
{
    signed::at_cut(e,e.copy);slots(rows);slots(wire);disjoint_leaves(rows,leaf);
}
// The envelope alone determines one integer exactly iff its endpoints coincide.
pub open spec fn inside(low:nat,high:nat,n:nat)->bool {low<=n<=high}
pub proof fn unique(low:nat,high:nat)
    requires low<=high,
    ensures (low==high) == (forall|n:nat| #[trigger] inside(low,high,n) ==> n==low),
{assert(inside(low,high,high));}
}
