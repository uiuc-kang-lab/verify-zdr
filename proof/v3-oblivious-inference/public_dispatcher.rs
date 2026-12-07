//! One fixed public publication opportunity. Private setup may finish late.
use crate::{checkpoint_queue::{self as fifo,Queue,Step},receipt_delivery as receipt,release_jitter as jitter};
use vstd::prelude::*;

verus! {
// A failed or as-yet unreturned syscall can be visible to a host even when
// the observer has received no byte. A stopped prefix may precede entry.
pub enum SendResult { PendingBeforeEnqueue, PendingAfterEnqueue, Failed(int), Accepted }
pub open spec fn enqueued(r:SendResult)->bool {
    r is PendingAfterEnqueue || r is Accepted
}
pub struct Attempt {pub entered:nat,pub returned:Option<nat>,pub result:SendResult}
pub struct Opportunity {pub wake:nat,pub send:Option<Attempt>,pub capacity:nat}
pub struct Phase {
    pub reached:bool,
    pub receipt:Option<nat>,
    pub record:Option<nat>,
    pub latch_stamp:Option<nat>,
    pub readable:bool,
}
pub open spec fn bit(p:Phase,cut:nat)->bool {
    receipt::on_time(receipt::both_complete(p.receipt,p.record),cut)
}
pub open spec fn leak(p:Phase,cut:nat)->Option<bool> {
    if p.reached {Some(bit(p,cut))} else {None}
}
pub open spec fn available(p:Phase,cut:nat,gate:nat)->bool {
    p.reached && p.readable && (p.latch_stamp matches Some(t) && cut<=t<gate)
}

// The dispatcher makes a single nonblocking attempt. No transition retries a
// missed lock or full queue. Pending prefixes retain syscall entry and any completed queue insertion.
pub type View=(Option<bool>,Option<nat>,Option<(bool,Attempt)>,Queue);
pub open spec fn view(q:Queue,p:Phase,cut:nat,gate:nat,op:Option<Opportunity>)->View {
    let pulse=leak(p,cut);
    match op {
        None=>(pulse,None,None,q),
        Some(o)=>{
            let call=if available(p,cut,gate) && o.wake>=gate && o.send.is_some() {
                Some((bit(p,cut),o.send.unwrap()))
            } else {None};
            let next=if call.is_some() && enqueued(call.unwrap().1.result) {
                fifo::advance(q,o.capacity,bit(p,cut),Step::Send)
            } else {q};
            (pulse,Some(o.wake),call,next)
        },
    }
}

// A stop after enqueue can already expose the packet before send returns.
// Concurrent receiver actions can be composed from the resulting FIFO state.
pub proof fn enqueued_prefix(q:Queue,p:Phase,cut:nat,gate:nat,o:Opportunity)
    requires available(p,cut,gate), o.wake>=gate, o.send.is_some(),
        enqueued(o.send.unwrap().result), !q.sent, !q.stopped, q.pending.len()<o.capacity,
    ensures ({
        let next=view(q,p,cut,gate,Some(o)).3;
        &&& next.sent
        &&& next.pending==q.pending.push(fifo::Item::Notification(bit(p,cut)))
        &&& next.received==q.received
    }),
{}

pub proof fn before_enqueue(q:Queue,p:Phase,cut:nat,gate:nat,o:Opportunity)
    requires o.send.is_none() || !enqueued(o.send.unwrap().result),
    ensures view(q,p,cut,gate,Some(o)).3==q,
{}

pub open spec fn split(a:Phase,b:Phase,cut:nat,gate:nat,op:Option<Opportunity>)->bool {
    leak(a,cut)!=leak(b,cut) || (op matches Some(o) && o.wake>=gate && o.send.is_some()
        && available(a,cut,gate)!=available(b,cut,gate))
}

pub proof fn fixed_opportunity(q:Queue,a:Phase,b:Phase,cut:nat,gate:nat,op:Option<Opportunity>)
    ensures (view(q,a,cut,gate,op)!=view(q,b,cut,gate,op))==split(a,b,cut,gate,op),
{}

// No universal c < 1 follows from a fixed target, even with timely latching
// and successful sends in both arms. Point-mass laws on these two permitted
// traces give an exact-time observer acceptance probabilities one and zero.
pub proof fn scheduler_witness(cut:nat,gate:nat)
    requires 0<cut<gate,
    ensures ({
        let q=Queue{pending:Seq::empty(),received:Seq::empty(),sent:false,stopped:false};
        let p=Phase{reached:true,receipt:Some(0),record:Some(0),latch_stamp:Some(cut),readable:true};
        let op=|t:nat| Some(Opportunity{wake:t,capacity:1,
            send:Some(Attempt{entered:t,returned:Some(t+1),result:SendResult::Accepted})});
        let a=view(q,p,cut,gate,op(gate));
        let b=view(q,p,cut,gate,op(gate+1));
        let test=|v:View| v.2 matches Some((_,s)) && s.entered==gate;
        &&& a.0==Some(true) && b.0==Some(true)
        &&& a.3==b.3 && a.3.pending==seq![fifo::Item::Notification(true)]
        &&& test(a) && !test(b)
    }),
{}

// One ordinary, unpoisoned publication. Indices order the mutex operations
// even if a monotonic clock reports the same nanosecond for several events.
pub struct Publication {
    pub acquire:nat,pub clock_return:nat,pub store:nat,pub unlock:nat,
    pub sample_ns:nat,pub value:bool,
}
pub enum LatchRead { Unreached, Empty, Busy, Value(bool) }
pub open spec fn ordered_publication(p:Publication,cut:nat,gate:nat)->bool {
    p.acquire<p.clock_return<p.store<p.unlock && cut<=p.sample_ns<gate
}
pub open spec fn latch_read(p:Publication,probe:Option<nat>,stop:nat)->LatchRead {
    match probe {
        Some(t) if t<=stop=>{
            if t<p.acquire {LatchRead::Empty}
            else if t<p.unlock {LatchRead::Busy}
            else {LatchRead::Value(p.value)}
        },
        _=>LatchRead::Unreached,
    }
}

// Project the ordinary mutex execution into the existing dispatch theorem.
// A successful sample before the gate can be published after the gate.
// The probe observes the publication only after the release of the lock.
pub proof fn publication_cut(base:Phase,p:Publication,cut:nat,gate:nat,probe:Option<nat>,stop:nat)
    requires base.reached,bit(base,cut)==p.value,ordered_publication(p,cut,gate),
        probe matches Some(t) ==> t!=p.acquire && t!=p.unlock,
    ensures ({
        let phase=Phase{latch_stamp:Some(p.sample_ns),
            readable:probe matches Some(t) && p.unlock<t<=stop,..base};
        let r=latch_read(p,probe,stop);
        &&& available(phase,cut,gate)==(r is Value)
        &&& r matches LatchRead::Value(b) ==> b==bit(phase,cut)
        &&& (probe matches Some(t) && p.acquire<t<p.unlock && t<=stop) ==> r==LatchRead::Busy
        &&& (probe matches Some(t) && t<p.acquire && t<=stop) ==> r==LatchRead::Empty
    }),
{}

// Same wall-clock sample, public wake, ready bit and callback probe. Only
// the order of the publisher's unlock relative to that probe changes.
pub proof fn publication_race(cut:nat,gate:nat,value:bool)
    requires cut<gate,
    ensures ({
        let p=Publication{acquire:1,clock_return:2,store:3,unlock:4,sample_ns:cut,value};
        let q=Publication{unlock:6,..p};
        &&& ordered_publication(p,cut,gate) && ordered_publication(q,cut,gate)
        &&& latch_read(p,Some(5),5)==LatchRead::Value(value)
        &&& latch_read(q,Some(5),5)==LatchRead::Busy
        &&& latch_read(q,Some(5),7)==LatchRead::Busy
    }),
{}

// Candidate probabilities for disjoint send-entry events at one public
// history. Missing mass includes stops, no call, and times outside the window.
pub open spec fn entry_mass(p:Seq<real>)->real decreases p.len() {
    if p.len()==0 {0real} else {entry_mass(p.drop_last())+p.last()}
}

pub(crate) proof fn least_entry(p:Seq<real>)->(k:int)
    requires p.len()>0,
    ensures 0<=k<p.len(), (p.len() as real)*p[k]<=entry_mass(p),
    decreases p.len(),
{
    if p.len()==1 {
        assert(p.drop_last().len()==0);
        assert(p[0]==p.last());
        assert(entry_mass(p.drop_last())==0real);
        assert(entry_mass(p)==p[0]);
        assert((p.len() as real)*p[0]==p[0]) by(nonlinear_arith) requires p.len()==1;
        0
    } else {
        let pre=p.drop_last();
        let j=least_entry(pre);
        let i=if p[j]<=p.last() {j} else {p.len()-1};
        assert(pre[j]==p[j]);
        assert((pre.len() as real)*p[i]<=(pre.len() as real)*p[j]) by(nonlinear_arith)
            requires p[i]<=p[j];
        assert((p.len() as real)*p[i]==(pre.len() as real)*p[i]+p[i]) by(nonlinear_arith)
            requires p.len()==pre.len()+1;
        assert(p[i]<=p.last());
        assert((pre.len() as real)*pre[j]<=entry_mass(pre));
        assert(entry_mass(p)==entry_mass(pre)+p.last());
        assert((p.len() as real)*p[i]<=entry_mass(p));
        i
    }
}

pub open spec fn entered_at(v:View,t:nat)->bool {
    v.2 matches Some((_,s)) && s.entered==t
}
pub open spec fn delayed_view(cut:nat,gate:nat,t:nat)->View {
    let q=Queue{pending:Seq::empty(),received:Seq::empty(),sent:false,stopped:false};
    let p=Phase{reached:true,receipt:Some(0),record:Some(0),latch_stamp:Some(cut),readable:true};
    let o=Opportunity{wake:gate,capacity:1,
        send:Some(Attempt{entered:t,returned:Some(t+1),result:SendResult::Accepted})};
    view(q,p,cut,gate,Some(o))
}

// Fix the simulator's conditional law FIRST. All N candidate real entry
// times must remain feasible under the same public history and stop rule.
// On finite hardware the witness needs a representable return at t+1.
pub proof fn fixed_law_lower_bound(cut:nat,gate:nat,p:Seq<real>)->(k:int)
    requires 0<cut<gate, p.len()>0, entry_mass(p)<=1real,
        forall|i:int| 0<=i<p.len() ==> 0real<=#[trigger] p[i],
    ensures 0<=k<p.len(), ({
        let t=gate+(k as nat);
        let v=delayed_view(cut,gate,t);
        &&& v.0==Some(true) && v.1==Some(gate) && v.3.pending==seq![fifo::Item::Notification(true)]
        &&& entered_at(v,t)
        &&& (p.len() as real)*(1real-p[k])>=(p.len() as real)-1real
    }),
{
    let k=least_entry(p);
    assert((p.len() as real)*(1real-p[k])==(p.len() as real)-(p.len() as real)*p[k]) by(nonlinear_arith);
    k
}

// Receipt timestamps bound send entry, even if the receiver runs before
// the sender returns. Every integral difference in the interval is possible
// under just these inequalities, including zero when receipt times differ.
pub proof fn entry_interval(left_lag:nat,right_lag:nat,l:nat,r:nat,diff:int)
    requires l<=left_lag,r<=right_lag,
    ensures -left_lag<=r as int-l as int<=right_lag,
        -left_lag<=diff<=right_lag ==> ({
            let left=if diff<0 {(-diff) as nat} else {0nat};
            let right=if diff>0 {diff as nat} else {0nat};
            left<=left_lag && right<=right_lag && right as int-left as int==diff
        }),
{}

// Separate dispatch laws can disagree on a wake or actual syscall. Each may
// be a function of the disclosed bit, the adversary's coins and a stop. H
// carries residual timing, kernel/transport and private-recipient observations.
pub struct Epoch<H> {
    pub initial:Queue,pub cut:nat,pub gate:nat,pub actual:Phase,pub ideal:Phase,
    pub actual_driver:spec_fn(Option<bool>)->Option<Opportunity>,
    pub ideal_driver:spec_fn(Option<bool>)->Option<Opportunity>,
    pub actual_remaining:H,pub ideal_remaining:H,
}
pub open spec fn exposed<H>(e:Epoch<H>)->bool {
    let op=(e.actual_driver)(leak(e.actual,e.cut));
    let other=(e.ideal_driver)(leak(e.ideal,e.cut));
    split(e.actual,e.ideal,e.cut,e.gate,op) || e.actual_remaining!=e.ideal_remaining
        || view(e.initial,e.ideal,e.cut,e.gate,op)!=view(e.initial,e.ideal,e.cut,e.gate,other)
}
pub open spec fn stopped<H>(e:Epoch<H>,actual:bool)->(View,H) {
    let p=if actual {e.actual} else {e.ideal};
    let d=if actual {e.actual_driver} else {e.ideal_driver};
    (view(e.initial,p,e.cut,e.gate,d(leak(p,e.cut))),
        if actual {e.actual_remaining} else {e.ideal_remaining})
}
pub proof fn stopped_bound<H>(n:nat,row:spec_fn(nat)->Epoch<H>,test:spec_fn((View,H))->bool)
    ensures ({
        let a=|i:nat| test(stopped(row(i),true));
        let b=|i:nat| test(stopped(row(i),false));
        let count=jitter::line(0,n,|i:nat| exposed(row(i)));
        &&& jitter::line(0,n,a)<=jitter::line(0,n,b)+count
        &&& jitter::line(0,n,b)<=jitter::line(0,n,a)+count
    }),
{
    let a=|i:nat| test(stopped(row(i),true));
    let b=|i:nat| test(stopped(row(i),false));
    assert forall|i:nat| #[trigger] a(i)!=b(i) implies exposed(row(i)) by {
        let e=row(i);
        fixed_opportunity(e.initial,e.actual,e.ideal,e.cut,e.gate,(e.actual_driver)(leak(e.actual,e.cut)));
    }
    jitter::line_residual(0,n,a,b,|i:nat| exposed(row(i)));
}

// Compare actual callback events in each arm. Capacity and an unissued
// attempt do not appear in a host trace unless observed separately in H.
pub open spec fn wake(op:Option<Opportunity>)->Option<nat> {
    match op {None=>None,Some(o)=>Some(o.wake)}
}
pub open spec fn issued(p:Phase,cut:nat,gate:nat,op:Option<Opportunity>)->Option<Attempt> {
    match op {
        Some(o) if available(p,cut,gate) && o.wake>=gate=>o.send,
        _=>None,
    }
}

// The single-sender FIFO has space at the linearization of an actual
// enqueue. No such requirement applies to a failed or unissued send.
pub open spec fn feasible(q:Queue,p:Phase,cut:nat,gate:nat,op:Option<Opportunity>)->bool {
    if let Some(a)=issued(p,cut,gate,op) {
        enqueued(a.result) ==> !q.sent && !q.stopped && q.pending.len()<op.unwrap().capacity
    } else {true}
}

pub open spec fn arms<H>(e:Epoch<H>)->(Option<Opportunity>,Option<Opportunity>) {
    ((e.actual_driver)(leak(e.actual,e.cut)),(e.ideal_driver)(leak(e.ideal,e.cut)))
}
pub open spec fn feasible_arms<H>(e:Epoch<H>)->bool {
    let (a,b)=arms(e);
    feasible(e.initial,e.actual,e.cut,e.gate,a) && feasible(e.initial,e.ideal,e.cut,e.gate,b)
}
pub open spec fn observed_difference<H>(e:Epoch<H>)->bool {
    let (a,b)=arms(e);
    leak(e.actual,e.cut)!=leak(e.ideal,e.cut) || wake(a)!=wake(b)
        || issued(e.actual,e.cut,e.gate,a)!=issued(e.ideal,e.cut,e.gate,b)
        || e.actual_remaining!=e.ideal_remaining
}

// For a common initial FIFO, differing capacities can change a matched
// enqueue only when exactly one side actually appends the notification.
pub open spec fn inserted(q:Queue,p:Phase,cut:nat,gate:nat,op:Option<Opportunity>)->bool {
    issued(p,cut,gate,op) matches Some(a) && enqueued(a.result) &&
        !q.sent && !q.stopped && q.pending.len()<op.unwrap().capacity
}
pub open spec fn insertion_difference<H>(e:Epoch<H>)->bool {
    let (a,b)=arms(e);
    inserted(e.initial,e.actual,e.cut,e.gate,a)!=inserted(e.initial,e.ideal,e.cut,e.gate,b)
}
pub open spec fn dispatch_difference<H>(e:Epoch<H>)->bool {
    observed_difference(e) || insertion_difference(e)
}
pub proof fn queue_dispatch<H>(e:Epoch<H>)
    ensures (stopped(e,true)!=stopped(e,false))==dispatch_difference(e),
            feasible_arms(e) ==> (dispatch_difference(e)==observed_difference(e)),
{
    let (a,b)=arms(e);
    if issued(e.actual,e.cut,e.gate,a).is_some() {assert(e.actual.reached);}
    if issued(e.ideal,e.cut,e.gate,b).is_some() {assert(e.ideal.reached);}
}
pub proof fn exact_dispatch<H>(e:Epoch<H>)
    requires feasible_arms(e),
    ensures (stopped(e,true)!=stopped(e,false))==observed_difference(e),
            observed_difference(e) ==> exposed(e),
{
    queue_dispatch(e);
    fixed_opportunity(e.initial,e.actual,e.ideal,e.cut,e.gate,arms(e).0);
}

pub proof fn observed_bound<H>(n:nat,row:spec_fn(nat)->Epoch<H>,test:spec_fn((View,H))->bool)
    ensures ({
        let a=|i:nat| test(stopped(row(i),true));
        let b=|i:nat| test(stopped(row(i),false));
        let count=jitter::line(0,n,|i:nat| dispatch_difference(row(i)));
        &&& jitter::line(0,n,a)<=jitter::line(0,n,b)+count
        &&& jitter::line(0,n,b)<=jitter::line(0,n,a)+count
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        observed_bound(i,row,test);
        queue_dispatch(row(i));
    }
}

// At the stop the first latch was busy, and the second dispatcher had
// woken without entering send. A hypothetical send in the second arm
// under the first driver would charge a difference absent in both traces.
pub proof fn masked_opportunity(q:Queue,cut:nat,gate:nat)
    requires cut<gate,
    ensures ({
        let p=Phase{reached:true,receipt:None,record:None,latch_stamp:Some(cut),readable:false};
        let a=Opportunity{wake:gate,capacity:0,send:Some(Attempt{entered:gate,returned:None,
            result:SendResult::PendingBeforeEnqueue})};
        let e=Epoch{initial:q,cut,gate,actual:p,ideal:Phase{readable:true,..p},
            actual_driver:|_:Option<bool>| Some(a),
            ideal_driver:|_:Option<bool>| Some(Opportunity{send:None,..a}),
            actual_remaining:(),ideal_remaining:()};
        &&& feasible_arms(e)
        &&& exposed(e)
        &&& !observed_difference(e)
        &&& stopped(e,true)==stopped(e,false)
    }),
{}
}

// The serial collector cannot start forwarding the addressed response until
// the public grant callback returns. None denotes a terminal stop before
// forwarding; Some(t) is a lower bound, including an announced delay target.
verus! {
pub open spec fn after_response_floor(registration:Option<nat>,floor:Option<nat>)->bool {
    registration matches Some(r) ==> (floor matches Some(t) && t<=r)
}

pub proof fn registration_floor(q:Queue,p:Phase,cut:nat,gate:nat,op:Option<Opportunity>,floor:Option<nat>)
    requires after_response_floor(p.receipt,floor),
    ensures ({
        let absent=Phase{receipt:None,..p};
        let possible=p.reached && receipt::on_time(floor,cut) && receipt::on_time(p.record,cut);
        &&& !possible ==> view(q,p,cut,gate,op)==view(q,absent,cut,gate,op)
        &&& possible == (exists|r:nat| after_response_floor(Some(r),floor)
            && leak(Phase{receipt:Some(r),..p},cut)==Some(true))
        &&& leak(absent,cut)!=Some(true)
    }),
{
    if p.reached && receipt::on_time(floor,cut) && receipt::on_time(p.record,cut) {
        let r=floor.unwrap();
        assert(after_response_floor(Some(r),floor)
            && leak(Phase{receipt:Some(r),..p},cut)==Some(true));
    }
}
}

verus! {
// accepted is the monotonic sample carried by the eventual successful grant
// event. published is when that event enters the public tape, possibly later.
// A serial collector forwards this epoch's response only after publication.
pub proof fn pending_grant_cut(q:Queue,p:Phase,cut:nat,gate:nat,op:Option<Opportunity>,
    accepted:Option<nat>,published:Option<nat>,snapshot:nat,before:nat,seen:bool)
    requires before<=snapshot, accepted.is_some()==published.is_some(),
        published matches Some(at) ==> accepted.unwrap()<=at,
        after_response_floor(p.receipt,published),
        seen ==> published.is_some() && published.unwrap()<=snapshot,
        !seen && published.is_some() ==> snapshot<=published.unwrap(),
    ensures ({
        let floor=if seen {accepted.unwrap()} else {before};
        &&& after_response_floor(p.receipt,Some(floor))
        &&& floor>=cut ==> view(q,p,cut,gate,op)==view(q,Phase{receipt:None,..p},cut,gate,op)
        &&& published.is_none() ==> p.receipt.is_none()
    }),
{
    let floor=if seen {accepted.unwrap()} else {before};
    registration_floor(q,p,cut,gate,op,Some(floor));
}
}

verus! {
pub open spec fn without_forced_registration(p:Phase,floor:Option<nat>,cut:nat)->Phase {
    if p.reached && receipt::on_time(floor,cut) && receipt::on_time(p.record,cut) {p}
    else {Phase{receipt:None,..p}}
}

pub open spec fn registration_epoch<H>(e:Epoch<H>,floors:(Option<nat>,Option<nat>))->Epoch<H> {
    Epoch{actual:without_forced_registration(e.actual,floors.0,e.cut),
        ideal:without_forced_registration(e.ideal,floors.1,e.cut),..e}
}

// Each arm can have its own floor and bit-dependent driver. H retains any
// other host observation, including timing effects outside the dispatcher.
pub proof fn registration_bound<H>(n:nat,row:spec_fn(nat)->Epoch<H>,
    floor:spec_fn(nat)->(Option<nat>,Option<nat>),test:spec_fn((View,H))->bool)
    requires forall|i:nat| i<n ==> after_response_floor(#[trigger] row(i).actual.receipt,floor(i).0)
        && after_response_floor(row(i).ideal.receipt,floor(i).1),
    ensures ({
        let a=|i:nat| test(stopped(row(i),true));
        let b=|i:nat| test(stopped(row(i),false));
        let cost=jitter::line(0,n,|i:nat| exposed(registration_epoch(row(i),floor(i))));
        &&& jitter::line(0,n,a)<=jitter::line(0,n,b)+cost
        &&& jitter::line(0,n,b)<=jitter::line(0,n,a)+cost
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        registration_bound(i,row,floor,test);
        let e=row(i);
        let f=floor(i);
        let cleaned=registration_epoch(e,f);
        registration_floor(e.initial,e.actual,e.cut,e.gate,(e.actual_driver)(leak(e.actual,e.cut)),f.0);
        registration_floor(e.initial,e.ideal,e.cut,e.gate,(e.ideal_driver)(leak(e.ideal,e.cut)),f.1);
        assert(stopped(e,true)==stopped(cleaned,true) && stopped(e,false)==stopped(cleaned,false));
        fixed_opportunity(cleaned.initial,cleaned.actual,cleaned.ideal,cleaned.cut,cleaned.gate,
            (cleaned.actual_driver)(leak(cleaned.actual,cleaned.cut)));
    }
}
}

verus! {
// On the enrolled client only the scoped request worker registers this
// receipt. None permits every exit path that failed to register.
pub open spec fn registered_before_exit(p:Phase,end:Option<nat>)->bool {
    match (p.receipt,end) {(Some(r),Some(t))=>r<=t,_=>true}
}

pub open spec fn from_worker_exit(p:Phase,end:Option<nat>,cut:nat)->Phase {
    if receipt::on_time(end,cut) && p.receipt.is_some() {Phase{receipt:Some(0),..p}} else {p}
}

pub proof fn worker_exit_view(q:Queue,p:Phase,cut:nat,gate:nat,op:Option<Opportunity>,end:Option<nat>)
    requires registered_before_exit(p,end),
    ensures view(q,p,cut,gate,op)==view(q,from_worker_exit(p,end,cut),cut,gate,op),
        receipt::on_time(end,cut) ==> (leak(p,cut)==if p.reached {
            Some(p.receipt.is_some() && receipt::on_time(p.record,cut))} else {None}),
{}

// Driver inputs, wake and send events, and the residual host view H remain
// in the comparison even on rows with an observed early worker exit.
pub open spec fn exited_epoch<H>(e:Epoch<H>,ends:(Option<nat>,Option<nat>))->Epoch<H> {
    Epoch{actual:from_worker_exit(e.actual,ends.0,e.cut),
        ideal:from_worker_exit(e.ideal,ends.1,e.cut),..e}
}
pub proof fn worker_exit_bound<H>(n:nat,row:spec_fn(nat)->Epoch<H>,
    end:spec_fn(nat)->(Option<nat>,Option<nat>),test:spec_fn((View,H))->bool)
    requires forall|i:nat| i<n ==> registered_before_exit(#[trigger] row(i).actual,end(i).0)
        && registered_before_exit(row(i).ideal,end(i).1),
    ensures ({
        let a=|i:nat| test(stopped(row(i),true));
        let b=|i:nat| test(stopped(row(i),false));
        let cost=jitter::line(0,n,|i:nat| exposed(exited_epoch(row(i),end(i))));
        &&& jitter::line(0,n,a)<=jitter::line(0,n,b)+cost
        &&& jitter::line(0,n,b)<=jitter::line(0,n,a)+cost
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        worker_exit_bound(i,row,end,test);
        let e=row(i);
        let cleaned=exited_epoch(e,end(i));
        worker_exit_view(e.initial,e.actual,e.cut,e.gate,(e.actual_driver)(leak(e.actual,e.cut)),end(i).0);
        worker_exit_view(e.initial,e.ideal,e.cut,e.gate,(e.ideal_driver)(leak(e.ideal,e.cut)),end(i).1);
        assert(stopped(e,true)==stopped(cleaned,true) && stopped(e,false)==stopped(cleaned,false));
        fixed_opportunity(cleaned.initial,cleaned.actual,cleaned.ideal,cleaned.cut,cleaned.gate,
            (cleaned.actual_driver)(leak(cleaned.actual,cleaned.cut)));
    }
}
}

use crate::mailbox_pipe::owner;
verus! {
// At the reached protected query the owner reads one matching local ticket.
// Its registered field already records whether the first candidate passed
// the envelope, admission and strict-cutoff checks. No absolute record time
// is needed by the dispatcher after this decision.
pub proof fn owner_cut_view(q:Queue,p:Phase,cut:nat,gate:nat,op:Option<Opportunity>,
    prefix:Seq<owner::Step>,query:int,ticket:bool,later:Seq<owner::Step>,joined:bool)
    requires p.reached,query>=0,owner::run(prefix).bit.is_none(),
        ticket==receipt::on_time(p.receipt,cut),
        owner::run(prefix).registered matches Some((offset,_)) ==> 0<=cut as int+offset,
    ensures ({
        let before=owner::run(prefix);
        let stamp=match before.registered {Some((delta,_))=>Some((cut as int+delta) as nat),None=>None};
        let actual=Phase{record:stamp,..p};
        let after=owner::run(prefix.push(owner::Step::Cutoff(query,ticket))+later);
        let frozen=Phase{receipt:Some(0),record:if after.bit==Some(true) {Some(0)} else {None},..p};
        &&& after.bit==leak(actual,cut)
        &&& view(q,actual,cut,gate,op)==view(q,frozen,cut,gate,op)
        &&& owner::joined_record(after,joined)==if after.bit==Some(true) && joined {
            Some(before.registered.unwrap().1)
        } else {None}
    }),
{
    owner::stopped_owner(prefix);
    owner::frozen_release(prefix,query,ticket,later,joined);
}
}

verus! {
// Accepted bytes in the client-to-owner direction of one scoped stream.
// Its other direction carries the preload, prompt decision and cutoff reply.
pub enum OwnerByte { Prompt, Admission, Ticket }
pub open spec fn control_value(b:OwnerByte,local:bool)->u8 {
    match b {OwnerByte::Prompt=>80,OwnerByte::Admission=>65,OwnerByte::Ticket=>if local {1} else {0}}
}
pub open spec fn client_bytes(bytes:Seq<OwnerByte>,local:bool)->Seq<u8> {
    bytes.map(|_:int,b:OwnerByte| control_value(b,local))
}

// recv(1) has returned the last byte of seen. Arbitrary stops, short
// progress and interleavings are allowed before this received prefix.
pub proof fn received_owner_ticket(bytes:Seq<OwnerByte>,local:bool,seen:Seq<u8>)
    requires seen.is_prefix_of(client_bytes(bytes,local)), seen.len()>0, seen.last()<=1,
    ensures bytes[seen.len()-1] is Ticket, (seen.last()==1)==local,
{
    let i=seen.len()-1;
    assert(seen[i]==client_bytes(bytes,local)[i]);
    assert(seen[i]==control_value(bytes[i],local));
}

pub proof fn owner_stream_cut(q:Queue,p:Phase,cut:nat,gate:nat,op:Option<Opportunity>,
    prefix:Seq<owner::Step>,query:int,bytes:Seq<OwnerByte>,seen:Seq<u8>,later:Seq<owner::Step>,joined:bool)
    requires p.reached, query>=0, owner::run(prefix).bit.is_none(),
        seen.is_prefix_of(client_bytes(bytes,receipt::on_time(p.receipt,cut))),
        seen.len()>0,seen.last()<=1,
        owner::run(prefix).registered matches Some((offset,_)) ==> 0<=cut as int+offset,
    ensures ({
        let before=owner::run(prefix);
        let stamp=match before.registered {Some((delta,_))=>Some((cut as int+delta) as nat),None=>None};
        let actual=Phase{record:stamp,..p};
        let after=owner::run(prefix.push(owner::Step::Cutoff(query,seen.last()==1))+later);
        let frozen=Phase{receipt:Some(0),record:if after.bit==Some(true) {Some(0)} else {None},..p};
        &&& after.bit==leak(actual,cut)
        &&& view(q,actual,cut,gate,op)==view(q,frozen,cut,gate,op)
        &&& owner::joined_record(after,joined)==if joined && after.bit==Some(true) {
            Some(before.registered.unwrap().1)
        } else {None}
    }),
{
    received_owner_ticket(bytes,receipt::on_time(p.receipt,cut),seen);
    owner_cut_view(q,p,cut,gate,op,prefix,query,seen.last()==1,later,joined);
}
}
