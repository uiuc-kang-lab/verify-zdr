//! Receiver-visible FIFO contents across an interrupted one-byte notification.
use vstd::prelude::*;

verus! {
pub enum Item { Foreign(Seq<u8>), Notification(bool) }
pub enum Step { Other(Seq<u8>), Send, StopSender, Receive }

pub struct Queue {
    pub pending: Seq<Item>,
    pub received: Seq<Item>,
    pub sent: bool,
    pub stopped: bool,
}

pub open spec fn advance(q: Queue, cap: nat, bit: bool, e: Step) -> Queue {
    match e {
        Step::Send if !q.sent && !q.stopped && q.pending.len()<cap =>
            Queue { pending:q.pending.push(Item::Notification(bit)), sent:true, ..q },
        Step::Other(bytes) if q.pending.len()<cap =>
            Queue { pending:q.pending.push(Item::Foreign(bytes)), ..q },
        Step::StopSender => Queue { stopped:true, ..q },
        Step::Receive if q.pending.len()>0 =>
            Queue { received:q.received.push(q.pending[0]), pending:q.pending.drop_first(), ..q },
        _ => q,
    }
}

pub open spec fn own(xs: Seq<Item>) -> Seq<Item> {
    xs.filter(|x:Item| x is Notification)
}

// The tag denotes provenance, including when a foreign datagram has the
// same byte. Erasing provenance yields equality for a byte-only receiver too.
pub open spec fn sound(q:Queue, bit:bool) -> bool {
    own(q.received+q.pending) == if q.sent { seq![Item::Notification(bit)] } else { Seq::empty() }
}

pub proof fn preserve(q:Queue, cap:nat, bit:bool, e:Step)
    requires sound(q,bit),
    ensures sound(advance(q,cap,bit,e),bit),
{
    let next=advance(q,cap,bit,e);
    let all=q.received+q.pending;
    match e {
        Step::Send if !q.sent && !q.stopped && q.pending.len()<cap => {
            assert(next.received+next.pending =~= all.push(Item::Notification(bit)));
            all.lemma_filter_push(Item::Notification(bit), |x:Item| x is Notification);
        },
        Step::Other(bytes) if q.pending.len()<cap => {
            assert(next.received+next.pending =~= all.push(Item::Foreign(bytes)));
            all.lemma_filter_push(Item::Foreign(bytes), |x:Item| x is Notification);
        },
        Step::Receive if q.pending.len()>0 => {
            assert(next.received+next.pending =~= all);
        },
        _ => {},
    }
}

// A public driver may change capacity and choose its next action after
// inspecting every queue state, including whether the previous send blocked.
pub open spec fn run(q:Queue, bit:bool, driver:spec_fn(nat,Queue)->(nat,Step),
    steps:nat) -> Queue
    decreases steps,
{
    if steps==0 { q } else {
        let i=(steps-1) as nat;
        let prev=run(q,bit,driver,i);
        let (cap,e)=driver(i,prev);
        advance(prev,cap,bit,e)
    }
}

pub proof fn stopped_prefix(q:Queue, bit:bool, driver:spec_fn(nat,Queue)->(nat,Step),
    steps:nat)
    requires sound(q,bit),
    ensures sound(run(q,bit,driver,steps),bit),
    decreases steps,
{
    if steps>0 {
        let i=(steps-1) as nat;
        stopped_prefix(q,bit,driver,i);
        let prev=run(q,bit,driver,i);
        let (cap,e)=driver(i,prev);
        preserve(prev,cap,bit,e);
    }
}
}

verus! {
// A Send event is a scheduling opportunity. Only a sender that has entered
// write by this tick can use it. Other receiver/queue actions proceed normally.
pub open spec fn timed_step(q:Queue, bit:bool, entry:nat, tick:nat, cap:nat, e:Step) -> Queue {
    if e is Send && tick<entry { q } else { advance(q,cap,bit,e) }
}

pub open spec fn at_tick(q:Queue, bit:bool, entry:nat, d:spec_fn(nat,Queue)->(nat,Step),
    n:nat) -> Queue decreases n,
{
    if n==0 {q} else {
        let i=(n-1) as nat;
        let prev=at_tick(q,bit,entry,d,i);
        let (cap,e)=d(i,prev);
        timed_step(prev,bit,entry,i,cap,e)
    }
}

// Each arm can have its own joint eligibility bit, timer wake, private
// preparation failure and entry time. Neither bit is observable on this
// channel until its sender wins an admission opportunity.
pub open spec fn admission(q:Queue,entry:nat,tick:nat,cap:nat,e:Step,bit:bool)->Option<bool> {
    if e is Send && !q.sent && !q.stopped && tick>=entry && q.pending.len()<cap {
        Some(bit)
    } else {None}
}

pub open spec fn unequal_admission(q:Queue,a:bool,b:bool,ea:nat,eb:nat,
    driver:spec_fn(nat,Queue)->(nat,Step),i:nat)->bool {
    let prev=at_tick(q,a,ea,driver,i);
    let (cap,e)=driver(i,prev);
    admission(prev,ea,i,cap,e,a)!=admission(prev,eb,i,cap,e,b)
}

pub proof fn joint_admission(q:Queue,a:bool,b:bool,ea:nat,eb:nat,
    driver:spec_fn(nat,Queue)->(nat,Step),n:nat)
    ensures ({
        let equal=forall|j:nat| j<=n ==> #[trigger] at_tick(q,a,ea,driver,j)==at_tick(q,b,eb,driver,j);
        equal==(forall|i:nat| i<n ==> !#[trigger] unequal_admission(q,a,b,ea,eb,driver,i))
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        joint_admission(q,a,b,ea,eb,driver,i);
        let prev=at_tick(q,a,ea,driver,i);
        if prev==at_tick(q,b,eb,driver,i) {
            let (cap,e)=driver(i,prev);
            assert((at_tick(q,a,ea,driver,n)!=at_tick(q,b,eb,driver,n))
                ==unequal_admission(q,a,b,ea,eb,driver,i)) by {
                if a!=b {
                    assert(prev.pending.push(Item::Notification(a)).last()==Item::Notification(a));
                    assert(prev.pending.push(Item::Notification(b)).last()==Item::Notification(b));
                }
            }
        }
        if forall|j:nat| j<=n ==> #[trigger] at_tick(q,a,ea,driver,j)==at_tick(q,b,eb,driver,j) {
            assert forall|j:nat| j<n implies !#[trigger] unequal_admission(q,a,b,ea,eb,driver,j) by {
                if j<i {
                    assert(forall|k:nat| k<=i ==> #[trigger] at_tick(q,a,ea,driver,k)==at_tick(q,b,eb,driver,k));
                }
            }
        } else if forall|j:nat| j<n ==> !#[trigger] unequal_admission(q,a,b,ea,eb,driver,j) {
            assert(forall|j:nat| j<i ==> !#[trigger] unequal_admission(q,a,b,ea,eb,driver,j));
            assert forall|j:nat| j<=n implies #[trigger] at_tick(q,a,ea,driver,j)==at_tick(q,b,eb,driver,j) by {
                if j>i {assert(j==n);}
            }
        }
    }
}

// Evaluate the exceptional event along the actual run alone. The ideal
// driver need not be consulted or constrained after the first difference.
pub open spec fn split_at(q:Queue, bit:bool, a:nat, b:nat,
    d:spec_fn(nat,Queue)->(nat,Step), i:nat) -> bool {
    let prev=at_tick(q,bit,a,d,i);
    let (cap,e)=d(i,prev);
    e is Send && !prev.stopped && !prev.sent && prev.pending.len()<cap &&
        (i>=a)!=(i>=b)
}

// Exact for the history of queue states, including arbitrary adaptive stops.
// A host that observes syscall entry directly has an additional observation.
pub proof fn admission_gap(q:Queue, bit:bool, a:nat, b:nat,
    d:spec_fn(nat,Queue)->(nat,Step), n:nat)
    ensures (forall|j:nat| j<=n ==> #[trigger] at_tick(q,bit,a,d,j)==at_tick(q,bit,b,d,j))
        <==> (forall|i:nat| i<n ==> !#[trigger] split_at(q,bit,a,b,d,i)),
{
    joint_admission(q,bit,bit,a,b,d,n);
    assert forall|i:nat| i<n implies #[trigger] split_at(q,bit,a,b,d,i)
        ==unequal_admission(q,bit,bit,a,b,d,i) by {};
    if forall|i:nat| i<n ==> !#[trigger] split_at(q,bit,a,b,d,i) {
        assert forall|i:nat| i<n implies !#[trigger] unequal_admission(q,bit,bit,a,b,d,i)
            by {assert(!split_at(q,bit,a,b,d,i));}
    } else {
        let i=choose|i:nat| i<n && #[trigger] split_at(q,bit,a,b,d,i);
        assert(unequal_admission(q,bit,bit,a,b,d,i));
    }
}
}

verus! {
// A seed may include a shared earlier transcript, a hidden commit time,
// scheduler randomness and a stopping horizon. Repeated seeds encode weight.
pub struct Coupled {
    pub initial: Queue,
    pub actual_bit: bool,
    pub ideal_bit: bool,
    pub actual_entry: nat,
    pub ideal_entry: nat,
    pub driver: spec_fn(nat,Queue)->(nat,Step),
    pub steps: nat,
}

pub open spec fn history(c:Coupled, bit:bool, entry:nat) -> Seq<Queue> {
    Seq::new(c.steps+1,|i:int| at_tick(c.initial,bit,entry,c.driver,i as nat))
}

pub open spec fn exceptional(c:Coupled) -> bool {
    exists|i:nat| i<c.steps && #[trigger] unequal_admission(c.initial,c.actual_bit,c.ideal_bit,c.actual_entry,c.ideal_entry,c.driver,i)
}

pub proof fn test_gap(n:nat, row:spec_fn(nat)->Coupled, test:spec_fn(nat,Seq<Queue>)->bool)
    ensures ({
        let left=|s:nat| test(s,history(row(s),row(s).actual_bit,row(s).actual_entry));
        let right=|s:nat| test(s,history(row(s),row(s).ideal_bit,row(s).ideal_entry));
        let charge=crate::release_jitter::line(0,n,|s:nat| exceptional(row(s)));
        &&& crate::release_jitter::line(0,n,left)<=crate::release_jitter::line(0,n,right)+charge
        &&& crate::release_jitter::line(0,n,right)<=crate::release_jitter::line(0,n,left)+charge
    }),
{
    let left=|s:nat| test(s,history(row(s),row(s).actual_bit,row(s).actual_entry));
    let right=|s:nat| test(s,history(row(s),row(s).ideal_bit,row(s).ideal_entry));
    assert forall|s:nat| (#[trigger] left(s))!=right(s) implies exceptional(row(s)) by {
        let c=row(s);
        joint_admission(c.initial,c.actual_bit,c.ideal_bit,c.actual_entry,c.ideal_entry,c.driver,c.steps);
        if !exceptional(c) {
            assert(history(c,c.actual_bit,c.actual_entry) =~= history(c,c.ideal_bit,c.ideal_entry));
        }
    }
    crate::release_jitter::line_residual(0,n,left,right,|s:nat| exceptional(row(s)));
}
}

verus! {
// If the receiver keeps its FIFO full up to a public gate and both writers
// enter by that gate, no constraint on entry skew or later queue pressure
// is needed for equality of every queue-state observation.
pub proof fn full_until_gate(q:Queue, bit:bool, a:nat, b:nat, gate:nat,
    d:spec_fn(nat,Queue)->(nat,Step), n:nat)
    requires a<=gate, b<=gate,
        forall|i:nat| i<gate && i<n ==> ({
            let prev=#[trigger] at_tick(q,bit,a,d,i);
            prev.pending.len()>=d(i,prev).0
        }),
    ensures forall|j:nat| j<=n ==> #[trigger] at_tick(q,bit,a,d,j)==at_tick(q,bit,b,d,j),
{
    assert forall|i:nat| i<n implies !#[trigger] split_at(q,bit,a,b,d,i) by {
        if i>=gate { assert(i>=a && i>=b); }
    }
    admission_gap(q,bit,a,b,d,n);
}
}

verus! {
// Missing or invalid protected reply: no sender entry anywhere in this
// finite observation. Otherwise the padded timer and validated byte are
// both prerequisites. The comparison arm can send at the padded target.
pub open spec fn prepared_entry(target:nat,reply:Option<nat>,horizon:nat)->nat {
    match reply {None=>horizon,Some(r)=>if target<r {r} else {target}}
}

pub open spec fn exposed_preparation(q:Queue,bit:bool,target:nat,reply:Option<nat>,
    d:spec_fn(nat,Queue)->(nat,Step),i:nat)->bool {
    let prev=at_tick(q,bit,target,d,i);
    let (cap,action)=d(i,prev);
    i>=target && !(reply matches Some(r) && r<=i) && action is Send
        && !prev.stopped && !prev.sent && prev.pending.len()<cap
}

// Prices this change separately from actual sender scheduling. The whole
// queue prefix is retained, even if a later dequeue would see the same bit.
pub proof fn staged_queue(q:Queue,bit:bool,target:nat,reply:Option<nat>,
    d:spec_fn(nat,Queue)->(nat,Step),n:nat)
    ensures ({
        let entry=prepared_entry(target,reply,n);
        (forall|j:nat| j<=n ==> #[trigger] at_tick(q,bit,target,d,j)==at_tick(q,bit,entry,d,j))
            == (forall|i:nat| i<n ==> !#[trigger] exposed_preparation(q,bit,target,reply,d,i))
    }),
{
    let entry=prepared_entry(target,reply,n);
    admission_gap(q,bit,target,entry,d,n);
    assert forall|i:nat| i<n implies #[trigger] split_at(q,bit,target,entry,d,i)
        == exposed_preparation(q,bit,target,reply,d,i) by {};
    if forall|i:nat| i<n ==> !#[trigger] split_at(q,bit,target,entry,d,i) {
        assert forall|i:nat| i<n implies !#[trigger] exposed_preparation(q,bit,target,reply,d,i)
            by {assert(!split_at(q,bit,target,entry,d,i));}
    } else {
        let i=choose|i:nat| i<n && #[trigger] split_at(q,bit,target,entry,d,i);
        assert(exposed_preparation(q,bit,target,reply,d,i));
    }
}
}

verus! {
// The addressed reference signals its recipient when the observer consumes
// this epoch's positive datagram. A foreign datagram can carry the same bytes.
pub open spec fn consumed_positive(old:Queue,new:Queue)->bool {
    new.received.len()==old.received.len()+1 &&
        new.received[old.received.len() as int]==Item::Notification(true)
}

pub proof fn staged_recipient(q:Queue,bit:bool,entry:nat,tick:nat,cap:nat,e:Step,
    state:crate::experiment::State<()>,owner:crate::addressed::Address,
    dest:crate::addressed::Address,grant:bool)
    requires state.0.awaiting_receipt.contains_key(crate::addressed::key(owner)),
    ensures ({
        let next=timed_step(q,bit,entry,tick,cap,e);
        let pulse=consumed_positive(q,next);
        let polled=crate::receipt_delivery::owner_poll(state,owner,dest,grant,pulse);
        let delivered=e is Receive && q.pending.len()>0 && q.pending[0]==Item::Notification(true);
        let bytes=state.0.awaiting_receipt[crate::addressed::key(owner)].record;
        &&& pulse==delivered
        &&& polled.2==(if delivered && owner==dest && grant {
            seq![crate::addressed::reply(owner,bytes)]
        } else {seq![]})
        &&& crate::receipt_delivery::owner_poll(polled.0,owner,dest,grant,pulse).2.len()==0
    }),
{}
}

verus! {
// Public disclosure at eligibility time and the later send are distinct
// observations of the same bit. The driver can choose its continuation
// after learning the bit; a prefix stopped before the cutoff has no suffix.
pub struct ReceiptEpoch {
    pub cutoff:nat,
    pub actual_reached:bool,
    pub cover_reached:bool,
    pub actual_commit:Option<nat>,
    pub cover_receipt:Option<nat>,
    pub cover_record:Option<nat>,
    pub initial:Queue,
    pub actual_entry:nat,
    pub cover_entry:nat,
    pub driver:spec_fn(bool,nat,Queue)->(nat,Step),
    pub steps:spec_fn(bool)->nat,
}

pub open spec fn disclosure(c:ReceiptEpoch,actual:bool)->Option<bool> {
    use crate::receipt_delivery::{both_complete,on_time};
    if actual {
        if c.actual_reached {Some(on_time(c.actual_commit,c.cutoff))} else {None}
    } else if c.cover_reached {
        Some(on_time(both_complete(c.cover_receipt,c.cover_record),c.cutoff))
    } else {None}
}

pub open spec fn after_cut(c:ReceiptEpoch,actual:bool)->Option<(bool,Seq<Queue>)> {
    match disclosure(c,actual) {
        None=>None,
        Some(b)=>{
            let entry=if actual {c.actual_entry} else {c.cover_entry};
            let d=bit_driver(c,b);
            Some((b,Seq::new((c.steps)(b)+1,|j:int| at_tick(c.initial,b,entry,d,j as nat))))
        }
    }
}

pub open spec fn bit_driver(c:ReceiptEpoch,bit:bool)->spec_fn(nat,Queue)->(nat,Step) {
    |j:nat,q:Queue| (c.driver)(bit,j,q)
}

pub open spec fn reached_difference(c:ReceiptEpoch)->bool {
    let a=disclosure(c,true);
    let b=disclosure(c,false);
    a!=b || (a matches Some(bit) && exists|i:nat| i<(c.steps)(bit) &&
        #[trigger] split_at(c.initial,bit,c.actual_entry,c.cover_entry,bit_driver(c,bit),i))
}

pub proof fn disclosed_queue(c:ReceiptEpoch)
    ensures (after_cut(c,true)!=after_cut(c,false))==reached_difference(c),
{
    if disclosure(c,true)==disclosure(c,false) {
        if let Some(b)=disclosure(c,true) {
            let d=bit_driver(c,b);
            admission_gap(c.initial,b,c.actual_entry,c.cover_entry,d,(c.steps)(b));
            let a=after_cut(c,true).unwrap().1;
            let r=after_cut(c,false).unwrap().1;
            if !reached_difference(c) {
                assert(forall|i:nat| i<(c.steps)(b) ==> !#[trigger] split_at(c.initial,b,c.actual_entry,c.cover_entry,d,i));
                assert forall|j:int| 0<=j<a.len() implies #[trigger] a[j]==r[j] by {
                    assert(at_tick(c.initial,b,c.actual_entry,d,j as nat)==at_tick(c.initial,b,c.cover_entry,d,j as nat));
                }
                assert(a =~= r);
            } else {
                let i=choose|i:nat| i<(c.steps)(b) && #[trigger] split_at(c.initial,b,c.actual_entry,c.cover_entry,d,i);
                if a==r {
                    assert forall|j:nat| j<=(c.steps)(b) implies
                        #[trigger] at_tick(c.initial,b,c.actual_entry,d,j)==at_tick(c.initial,b,c.cover_entry,d,j)
                        by {assert(a[j as int]==r[j as int]);}
                    assert(!split_at(c.initial,b,c.actual_entry,c.cover_entry,d,i));
                }
            }
        }
    }
}

// H contains all remaining observations (including timing, errors and
// recipient polls) in the supplied coupled rows. Dependence is unrestricted.
pub proof fn application_cut_bound<H>(n:nat,row:spec_fn(nat)->ReceiptEpoch,
    observed:spec_fn(nat,bool)->H,test:spec_fn(H,Option<(bool,Seq<Queue>)>)->bool)
    ensures ({
        let l=|i:nat| test(observed(i,true),after_cut(row(i),true));
        let r=|i:nat| test(observed(i,false),after_cut(row(i),false));
        let diff=|i:nat| reached_difference(row(i)) || observed(i,true)!=observed(i,false);
        let cost=crate::release_jitter::line(0,n,diff);
        &&& crate::release_jitter::line(0,n,l)<=crate::release_jitter::line(0,n,r)+cost
        &&& crate::release_jitter::line(0,n,r)<=crate::release_jitter::line(0,n,l)+cost
    }),
{
    let l=|i:nat| test(observed(i,true),after_cut(row(i),true));
    let r=|i:nat| test(observed(i,false),after_cut(row(i),false));
    let diff=|i:nat| reached_difference(row(i)) || observed(i,true)!=observed(i,false);
    assert forall|i:nat| #[trigger] l(i)!=r(i) implies diff(i) by {disclosed_queue(row(i));}
    crate::release_jitter::line_residual(0,n,l,r,diff);
}
}
