//! Joint count feasibility at a global cut of the addressed transport scheduler.
use crate::frontier::*;
use vstd::prelude::*;
verus! {
pub struct Addressed { pub lane:nat, pub event:Event }

pub open spec fn local(row:Addressed, lane:int)->Event {
    if row.lane==lane { row.event } else { Event::Wait }
}
pub open spec fn clocked(log:Seq<Addressed>,lane:int)->Seq<Event> {
    log.map(|_:int,row:Addressed|local(row,lane))
}
pub open spec fn selected(log:Seq<Addressed>,lane:int)->Seq<Event> decreases log.len() {
    if log.len()==0 { seq![] } else {
        let prefix=selected(log.drop_last(),lane);
        if log.last().lane==lane { prefix.push(log.last().event) } else {prefix}
    }
}
pub proof fn idle_cuts(log:Seq<Addressed>,lane:int)
    ensures scan(clocked(log,lane))==scan(selected(log,lane)), decreases log.len(),
{
    if log.len()>0 {
        idle_cuts(log.drop_last(),lane);
        assert(clocked(log,lane).drop_last() =~= clocked(log.drop_last(),lane));
        if log.last().lane==lane {
            assert(selected(log,lane).drop_last() =~= selected(log.drop_last(),lane));
        }
    }
}
pub open spec fn transition(before:Seq<Kernel>,row:Addressed,after:Seq<Kernel>)->bool {
    &&& before.len()==after.len()
    &&& row.lane<after.len()
    &&& forall|i:int| 0<=i<after.len() ==> #[trigger] legal(before[i],local(row,i),after[i])
}
pub open spec fn possible(log:Seq<Addressed>,end:Seq<Kernel>)->bool decreases log.len() {
    if log.len()==0 {
        forall|i:int|0<=i<end.len() ==> #[trigger] end[i]==at(initial(),0)
    } else {
        exists|b:Seq<Kernel>| possible(log.drop_last(),b) && #[trigger] transition(b,log.last(),end)
    }
}
pub open spec fn enrolled(log:Seq<Addressed>,n:nat)->bool decreases log.len() {
    log.len()==0 || (log.last().lane<n && enrolled(log.drop_last(),n))
}
pub proof fn product(log:Seq<Addressed>,end:Seq<Kernel>)
    ensures possible(log,end)==(enrolled(log,end.len()) && forall|i:int|0<=i<end.len()
        ==> #[trigger] reachable(clocked(log,i),end[i])), decreases log.len(),
{
    if log.len()>0 {
        let prefix=log.drop_last();
        if possible(log,end) {
            let b=choose|b:Seq<Kernel>| possible(prefix,b) && #[trigger] transition(b,log.last(),end);
            product(prefix,b);
            assert forall|i:int|0<=i<end.len() implies #[trigger] reachable(clocked(log,i),end[i]) by {
                assert(clocked(log,i).drop_last() =~= clocked(prefix,i));
                assert(reachable(clocked(prefix,i),b[i]));
                assert(legal(b[i],local(log.last(),i),end[i]));
                assert(clocked(log,i).last()==local(log.last(),i));
                assert(exists|k:Kernel|reachable(clocked(log,i).drop_last(),k) &&
                    #[trigger] legal(k,clocked(log,i).last(),end[i]));
            }
        }
        if enrolled(log,end.len()) && forall|i:int|0<=i<end.len() ==> #[trigger] reachable(clocked(log,i),end[i]) {
            let b=Seq::new(end.len(),|i:int|choose|k:Kernel|reachable(clocked(prefix,i),k)
                    && #[trigger] legal(k,local(log.last(),i),end[i]));
            assert forall|i:int|0<=i<end.len() implies {
                let node = #[trigger] b[i];
                reachable(clocked(prefix,i),node) && legal(node,local(log.last(),i),end[i])
            } by {
                assert(clocked(log,i).drop_last() =~= clocked(prefix,i));
                assert(reachable(clocked(log,i),end[i]));
                let k=choose|k:Kernel|reachable(clocked(log,i).drop_last(),k)
                    && #[trigger] legal(k,clocked(log,i).last(),end[i]);
                assert(exists|k:Kernel|reachable(clocked(prefix,i),k) && #[trigger] legal(k,local(log.last(),i),end[i]));
            }
            assert forall|i:int|0<=i<end.len() implies #[trigger] legal(b[i],local(log.last(),i),end[i]) by {};
            assert forall|i:int|0<=i<b.len() implies #[trigger] reachable(clocked(prefix,i),b[i]) by {};
            product(prefix,b);
            assert(transition(b,log.last(),end));
            assert(possible(prefix,b));
            assert(possible(log,end));
        }
    } else {
        assert forall|i:int|0<=i<end.len() implies reachable(clocked(log,i),end[i])==(#[trigger] end[i]==at(initial(),0)) by {};
    }
}
pub proof fn joint_interval(log:Seq<Addressed>,end:Seq<Kernel>)
    ensures possible(log,end)==(enrolled(log,end.len()) && forall|i:int|0<=i<end.len()
        ==> #[trigger] describes(scan(selected(log,i)),end[i])),
{
    product(log,end);
    if possible(log,end) {
        assert forall|i:int|0<=i<end.len() implies #[trigger] describes(scan(selected(log,i)),end[i]) by {
            assert(reachable(clocked(log,i),end[i])); exact(clocked(log,i),end[i]); idle_cuts(log,i);
        }
    } else if enrolled(log,end.len()) && forall|i:int|0<=i<end.len() ==> #[trigger] describes(scan(selected(log,i)),end[i]) {
        assert forall|i:int|0<=i<end.len() implies #[trigger] reachable(clocked(log,i),end[i]) by {
            assert(describes(scan(selected(log,i)),end[i])); exact(clocked(log,i),end[i]); idle_cuts(log,i);
        }
    }
}

pub proof fn crossed_peer()
    ensures ({
        let log=seq![Addressed{lane:0,event:Event::Begin(7)}, Addressed{lane:1,event:Event::PeerReturn(3)}];
        forall|end:Seq<Kernel>| end.len()==2 ==> !#[trigger] possible(log,end)
    }),
{
    let log=seq![Addressed{lane:0,event:Event::Begin(7)}, Addressed{lane:1,event:Event::PeerReturn(3)}];
    reveal_with_fuel(selected,3);
    assert(selected(log,1)==seq![Event::PeerReturn(3)]);
    reveal_with_fuel(scan,2);
    assert forall|end:Seq<Kernel>| end.len()==2 implies !#[trigger] possible(log,end) by {
        joint_interval(log,end);
        assert(!describes(scan(selected(log,1)),end[1]));
    }
}
}
