//! Project the atomic publication through the attributed datagram receiver.
use crate::{atomic_publication as slot,checkpoint_queue as q,joint as j};
use vstd::prelude::*;

verus! {
// The arm's own return timing, errors, truncation, foreign bytes and any
// other observations belong in O. Only a qualified single-byte payload is
// reconstructed. This projection applies to one address and one epoch.
pub type Base<O>=(O,bool);
pub type View<O>=(Base<O>,Option<u8>);
pub open spec fn wire(bit:bool)->u8 {if bit {1} else {0}}

// A FIFO populated by the sole dispatcher may contain arbitrary foreign
// datagrams. A successful attributed head read fixes the returned bit.
pub proof fn head(queue:q::Queue,bit:bool,b:bool)
    requires q::sound(queue,bit),queue.pending.len()>0,queue.pending.first()==q::Item::Notification(b),
    ensures queue.sent && b==bit,
{
    let data=queue.received+queue.pending;
    assert(data[queue.received.len() as int]==q::Item::Notification(b));
    assert(data.contains(q::Item::Notification(b)));
    data.lemma_filter_contains(|x:q::Item| x is Notification,queue.received.len() as int);
}

// The FIFO is offered only an actual successful probe's value. A failed
// enqueue or a stopped sender leaves this same invariant intact.
pub proof fn enqueue(queue:q::Queue,bit:bool,h:Seq<slot::Event>,cap:nat)
    requires q::sound(queue,bit),
        slot::first_value(h) matches Some(b) ==> b==wire(bit),
    ensures ({
        let (_,r)=slot::instruction(slot::byte(h),slot::Event::Probe);
        let next=match r {
            slot::Result::Sample(Some(b))=>q::advance(queue,cap,b==1,q::Step::Send),
            _=>queue,
        };
        q::sound(next,bit)
    }),
{
    slot::exact(h);
    q::preserve(queue,cap,bit,q::Step::Send);
}

pub open spec fn remember(old:Option<bool>,release:Option<bool>)->Option<bool> {
    if old.is_some() {old} else {release}
}
pub open spec fn payload(own:bool,bit:Option<bool>)->Option<u8> {
    if own {Some(wire(bit.unwrap_or(false)))} else {None}
}

// Ordinary blocking receiver model. Clock samples bracket recvmsg. The
// recorded return sample may lag the dequeue. No client-side clock or PC
// is available to the observer used by this distinguishing test.
pub struct Observation {
    pub begin:nat,pub returned:nat,pub value:u8,
}
pub open spec fn receive(queue:q::Queue,begin:nat,enqueued:nat,dequeued:nat,stamp:nat)
    ->Option<(q::Queue,Observation)> {
    if begin>dequeued || enqueued>dequeued || dequeued>stamp || queue.pending.len()==0 {None}
    else {match queue.pending.first() {
        q::Item::Notification(b)=>Some((q::advance(queue,1,b,q::Step::Receive),
            Observation{begin,returned:stamp,value:wire(b)})),
        _=>None,
    }}
}

// A qualified receive spends the sole notification. Arbitrary later FIFO
// actions (including another send and foreign traffic) cannot replenish it.
pub proof fn consumes(queue:q::Queue,bit:bool,begin:nat,enqueued:nat,dequeued:nat,stamp:nat,
    driver:spec_fn(nat,q::Queue)->(nat,q::Step),steps:nat)
    requires q::sound(queue,bit),
    ensures match receive(queue,begin,enqueued,dequeued,stamp) {None=>true, Some((after,observation))=>{
        let later=q::run(after,bit,driver,steps);
        &&& observation.value==wire(bit)
        &&& q::own(later.pending).len()==0
    }},
{
    if let Some((after,obs))=receive(queue,begin,enqueued,dequeued,stamp) {
        let b=match queue.pending.first() {q::Item::Notification(b)=>b,_=>false};
        spent(queue,bit,b,driver,steps);
        assert(obs.value==wire(bit));
    }
}

proof fn spent(queue:q::Queue,bit:bool,b:bool,driver:spec_fn(nat,q::Queue)->(nat,q::Step),steps:nat)
    requires q::sound(queue,bit),queue.pending.len()>0,queue.pending.first()==q::Item::Notification(b),
    ensures b==bit, ({
        let after=q::advance(queue,1,bit,q::Step::Receive);
        q::own(q::run(after,bit,driver,steps).pending).len()==0
    }),
{
    let after=q::advance(queue,1,bit,q::Step::Receive);
    head(queue,bit,b);
    q::preserve(queue,1,bit,q::Step::Receive);
    assert(after.received[queue.received.len() as int]==q::Item::Notification(bit));
    consumed_forward(after,bit,driver,steps);
    let end=q::run(after,bit,driver,steps);
    let mark=end.received.index_of(q::Item::Notification(bit));
    end.received.lemma_filter_contains(|x:q::Item| x is Notification,mark);
    Seq::filter_distributes_over_add(end.received,end.pending,|x:q::Item| x is Notification);
    assert(q::own(end.received).contains(q::Item::Notification(bit)));
    assert(q::own(end.received).len()>0);
    assert(q::own(end.received)+q::own(end.pending)==seq![q::Item::Notification(bit)]);
    let seen=q::own(end.received); let pending=q::own(end.pending);
    assert((seen+pending).len()==seen.len()+pending.len());
    assert(seq![q::Item::Notification(bit)].len()==1);
    assert(pending.len()==0);
}

// One tracked ordinary non-peeking call. Keep all raw observations in
// history, including errors, ancillary bytes, clocks and partial copies.
pub enum ReadStage { BeforeUnlink, InFlight, FailedAfterUnlink, Qualified }
pub open spec fn read_cut<H>(queue:q::Queue,bit:bool,stage:ReadStage,history:H)
    ->(q::Queue,H,Option<u8>) {
    let after=if stage==ReadStage::BeforeUnlink {queue} else {q::advance(queue,1,bit,q::Step::Receive)};
    let byte=if stage==ReadStage::Qualified {Some(wire(bit))} else {None};
    (after,history,byte)
}
pub proof fn stopped_copy<H>(queue:q::Queue,bit:bool,b:bool,stage:ReadStage,history:H,
    driver:spec_fn(nat,q::Queue)->(nat,q::Step),steps:nat)
    requires q::sound(queue,bit),queue.pending.len()>0,queue.pending.first()==q::Item::Notification(b),
    ensures ({
        let (after,raw,byte)=read_cut(queue,bit,stage,history);
        &&& raw==history
        &&& byte==(if stage==ReadStage::Qualified {Some(wire(b))} else {None})
        &&& if stage==ReadStage::BeforeUnlink {after==queue} else {
            &&& after.pending==queue.pending.drop_first()
            &&& q::own(q::run(after,bit,driver,steps).pending).len()==0
        }
    }),
{
    spent(queue,bit,b,driver,steps);
}

proof fn consumed_forward(queue:q::Queue,bit:bool,driver:spec_fn(nat,q::Queue)->(nat,q::Step),steps:nat)
    requires q::sound(queue,bit),queue.sent,queue.received.contains(q::Item::Notification(bit)),
    ensures ({ let end=q::run(queue,bit,driver,steps);
        end.sent && q::sound(end,bit) && end.received.contains(q::Item::Notification(bit)) }),
    decreases steps,
{
    if steps>0 {
        let n=(steps-1) as nat;
        consumed_forward(queue,bit,driver,n);
        let prev=q::run(queue,bit,driver,n);
        let (cap,e)=driver(n,prev);
        q::preserve(prev,cap,bit,e);
        if e==q::Step::Receive && prev.pending.len()>0 {
            let k=prev.received.index_of(q::Item::Notification(bit));
            assert(prev.received.push(prev.pending[0])[k]==q::Item::Notification(bit));
        }
    }
}

// Fix all sender events and even the dequeue time. If the delay to the
// observer's clock sample remains unspecified there can be N disjoint
// returned-time events under these same input facts.
pub proof fn receiver_lower_bound(bit:bool,begin:nat,gate:nat,p:Seq<real>)->(k:int)
    requires begin<=gate,p.len()>0,crate::public_dispatcher::entry_mass(p)<=1real,
        forall|i:int| 0<=i<p.len() ==> 0real<=#[trigger] p[i],
    ensures 0<=k<p.len(), ({
        let empty=q::Queue{pending:Seq::empty(),received:Seq::empty(),sent:false,stopped:false};
        let sent=q::advance(empty,1,bit,q::Step::Send);
        let t=gate+(k as nat);
        let sample=receive(sent,begin,gate,gate,t);
        &&& sample matches Some((end,o)) && o.returned==t && o.begin==begin && o.value==wire(bit)
            && end.pending.len()==0 && end.received==seq![q::Item::Notification(bit)]
        &&& (p.len() as real)*(1real-p[k])>=(p.len() as real)-1real
    }),
{
    let k=crate::public_dispatcher::least_entry(p);
    assert((p.len() as real)*(1real-p[k])==(p.len() as real)-(p.len() as real)*p[k]) by(nonlinear_arith);
    k
}

// Linux's packet timestamp uses realtime. A userspace realtime sample is
// bracketed by two monotonic reads. The offset can move in either direction.
// All times are integer ticks and delta is signed (realtime may step back).
pub struct PacketClock { pub gate:int, pub returned:int, pub after:int, pub delta:int, pub drift:nat }
pub open spec fn feasible(c:PacketClock,t:int,s:int)->bool {
    c.gate<=t<=c.returned && c.returned<=s<=c.after &&
        -(c.drift as int)<=c.delta-(s-t)<=c.drift
}
pub open spec fn span(c:PacketClock,t:int)->bool {
    c.gate<=t<=c.returned && c.returned-c.delta-c.drift<=t<=c.after-c.delta+c.drift
}
pub proof fn exact_span(c:PacketClock,t:int)
    requires c.returned<=c.after,
    ensures span(c,t)==(exists|s:int| #[trigger] feasible(c,t,s)),
{
    if span(c,t) {
        let s=if t+c.delta<c.returned {c.returned}
            else if t+c.delta>c.after {c.after} else {t+c.delta};
        assert(feasible(c,t,s));
    }
}

// A packet stamp precedes queue insertion. Even an exact packet clock
// leaves every pair of ordered enqueue/dequeue ticks through return feasible
// under order alone. This exposes the remaining scheduler obligation.
pub proof fn queue_interval(c:PacketClock,t:int,enqueue:int,dequeue:int)
    requires c.returned<=c.after,
    ensures (span(c,t) && t<=enqueue<=dequeue<=c.returned) ==
        (exists|s:int| #[trigger] feasible(c,t,s) && t<=enqueue<=dequeue<=c.returned),
{
    exact_span(c,t);
}

// One timing law chosen before the simulator. The label denotes an
// unmeasured prompt in an equal-disclosure class. Preserve the original
// conditional schedule everywhere outside that class.
pub open spec fn completion<P>(label:spec_fn(P)->Option<nat>,baseline:spec_fn(P,nat)->nat,
    gate:nat,prompt:P,seed:nat)->nat {
    match label(prompt) {Some(i)=>gate+i, None=>baseline(prompt,seed)}
}

pub proof fn fixed_law<P>(label:spec_fn(P)->Option<nat>,baseline:spec_fn(P,nat)->nat,
    prompts:Seq<P>,seen:Seq<P>,begin:nat,gate:nat,bit:bool,p:Seq<real>)
    requires begin<=gate, prompts.len()==p.len(), p.len()>0,
        forall|i:int| 0<=i<prompts.len() ==> label(#[trigger] prompts[i])==Some(i as nat),
        forall|i:int| 0<=i<seen.len() ==> label(#[trigger] seen[i]).is_none(),
        forall|i:int| 0<=i<p.len() ==> 0real<=#[trigger] p[i],
        crate::public_dispatcher::entry_mass(p)<=1real,
    ensures
        forall|i:int,z:nat| 0<=i<seen.len() ==>
            #[trigger] completion(label,baseline,gate,seen[i],z)==baseline(seen[i],z),
        forall|i:int,z:nat| 0<=i<prompts.len() ==> ({
            let t=#[trigger] completion(label,baseline,gate,prompts[i],z);
            let empty=q::Queue{pending:Seq::empty(),received:Seq::empty(),sent:false,stopped:false};
            let sent=q::advance(empty,1,bit,q::Step::Send);
            let sample=receive(sent,begin,t,t,t);
            &&& sample matches Some((_,o)) && o.returned==gate+i && o.value==wire(bit)
        }),
        // Under one uniform private choice, the sum of the real conditional
        // acceptance rates is N. The ideal sum is exactly entry_mass(p):
        // its clock law is independent of that choice at this stop.
        (p.len() as real)-crate::public_dispatcher::entry_mass(p)>=(p.len() as real)-1real,
        exists|k:int| 0<=k<p.len() && (p.len() as real)*(1real-#[trigger] p[k])>=(p.len() as real)-1real,
{
    let index=crate::public_dispatcher::least_entry(p);
    assert((p.len() as real)*(1real-p[index])==(p.len() as real)-(p.len() as real)*p[index]) by(nonlinear_arith);
}

// Uniform hidden labels and an independently generated ideal return. Sum
// the joint test over the actual ideal atoms, including absence of a read.
pub open spec fn yes_count(n:nat,gate:nat,returned:Option<nat>)->nat decreases n {
    if n==0 {0} else {yes_count((n-1) as nat,gate,returned)+
        if returned==Some((gate+n-1) as nat) {1nat} else {0nat}}
}
proof fn one_label(n:nat,gate:nat,ret:Option<nat>)
    ensures yes_count(n,gate,ret)==if ret matches Some(t) && gate<=t<gate+n {1nat} else {0nat},
    decreases n,
{
    if n>0 {one_label((n-1) as nat,gate,ret);}
}
pub type ClockAtoms=Seq<(Option<nat>,real)>;
pub open spec fn clock_mass(a:ClockAtoms)->real decreases a.len() {
    if a.len()==0 {0real} else {clock_mass(a.drop_last())+a.last().1}
}
pub open spec fn joint_yes(n:nat,gate:nat,a:ClockAtoms)->real decreases a.len() {
    if a.len()==0 {0real} else {joint_yes(n,gate,a.drop_last())+
        a.last().1*(yes_count(n,gate,a.last().0) as real)}
}
pub proof fn uniform_test(n:nat,gate:nat,a:ClockAtoms)
    requires forall|i:int| 0<=i<a.len() ==> 0real<=#[trigger] a[i].1,
    ensures joint_yes(n,gate,a)<=clock_mass(a),
        clock_mass(a)<=1real ==> (n as real)-joint_yes(n,gate,a)>=(n as real)-1real,
    decreases a.len(),
{
    if a.len()>0 {
        let pre=a.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies 0real<=#[trigger] pre[i].1 by {assert(pre[i]==a[i]);}
        uniform_test(n,gate,pre);
        one_label(n,gate,a.last().0);
        assert(a.last().1==a[a.len()-1].1);
        let c=yes_count(n,gate,a.last().0);
        assert(c==0 || c==1);
        assert(a.last().1*(c as real)<=a.last().1) by(nonlinear_arith)
            requires a.last().1>=0real, c<=1;
    }
}

// The existing bit may depend arbitrarily on the prompt. Fix all
// independent coins, including the simulator's responses on both bit
// values. The two possible timestamps can identify at most two labels.
pub type Choices=(Option<nat>,Option<nat>);
pub open spec fn bit_yes(n:nat,gate:nat,choices:Choices,bit:spec_fn(nat)->bool)->nat decreases n {
    if n==0 {0} else {
        let i=(n-1) as nat;
        let t=if bit(i) {choices.1} else {choices.0};
        bit_yes(i,gate,choices,bit)+(if t==Some(gate+i) {1nat} else {0nat})
    }
}
pub proof fn two_labels(n:nat,gate:nat,c:Choices,bit:spec_fn(nat)->bool)
    ensures bit_yes(n,gate,c,bit)<=yes_count(n,gate,c.0)+yes_count(n,gate,c.1),
        bit_yes(n,gate,c,bit)<=2,
    decreases n,
{
    if n>0 {two_labels((n-1) as nat,gate,c,bit);}
    one_label(n,gate,c.0);
    one_label(n,gate,c.1);
}

// Conditional on a causal state, the reader can have an arbitrary clock
// law. Each public seed defines a test on the state before sampling. Mix
// their gaps using the same seed weights in both arms.
pub type ClockState<H>=(H,nat,nat,u8); // retained history, begin, monotonic reference, byte
pub type Seed=(nat,real);
pub type ClockLaw<H>=spec_fn(ClockState<H>,nat)->nat;
pub type StateTest<H>=spec_fn(ClockState<H>)->bool;
pub type Rate<H>=spec_fn(StateTest<H>)->real;

pub open spec fn before_sample<H>(law:ClockLaw<H>,z:nat,test:spec_fn((H,Observation))->bool)->StateTest<H> {
    |s:ClockState<H>| test((s.0,Observation{begin:s.1,returned:s.2+law(s,z),value:s.3}))
}
pub open spec fn weight(seeds:Seq<Seed>)->real decreases seeds.len() {
    if seeds.len()==0 {0real} else {seeds[0].1+weight(seeds.skip(1))}
}
pub open spec fn sampled<H>(rate:Rate<H>,seeds:Seq<Seed>,law:ClockLaw<H>,test:spec_fn((H,Observation))->bool)->real
    decreases seeds.len() {
    if seeds.len()==0 {0real} else {
        seeds[0].1*rate(before_sample(law,seeds[0].0,test))+sampled(rate,seeds.skip(1),law,test)
    }
}
pub proof fn common_clock<H>(left:Rate<H>,right:Rate<H>,seeds:Seq<Seed>,law:ClockLaw<H>,
    test:spec_fn((H,Observation))->bool,eps:real)
    requires forall|i:int| 0<=i<seeds.len() ==> 0real<=#[trigger] seeds[i].1,
        forall|f:StateTest<H>| -eps<=#[trigger] left(f)-right(f)<=eps,
    ensures ({
        let gap=sampled(left,seeds,law,test)-sampled(right,seeds,law,test);
        -(weight(seeds)*eps)<=gap<=weight(seeds)*eps
    }),
    decreases seeds.len(),
{
    if seeds.len()>0 {
        let rest=seeds.skip(1);
        assert forall|i:int| 0<=i<rest.len() implies 0real<=#[trigger] rest[i].1 by {
            assert(rest[i]==seeds[i+1]);
        }
        common_clock(left,right,rest,law,test,eps);
        let f=before_sample(law,seeds[0].0,test);
        let a=left(f); let b=right(f); let w=seeds[0].1;
        assert(-eps<=a-b<=eps);
        assert(-(w*eps)<=w*a-w*b<=w*eps) by(nonlinear_arith)
            requires -eps<=a-b<=eps, w>=0real;
        assert((w+weight(rest))*eps==w*eps+weight(rest)*eps) by(nonlinear_arith);
    }
}

// Finite joint laws at the receive boundary. A row denotes the same
// retained state and exact continuation in both arms. Each weight is the
// state mass times that arm's conditional continuation probability.
pub struct ClockAtom<H,O> {
    pub state:H, pub outcome:O,
    pub left_mass:real, pub right_mass:real,
    pub left_kernel:real, pub right_kernel:real,
}
pub open spec fn smaller(a:real,b:real)->real { if a<=b {a} else {b} }
pub open spec fn atom_mass<H,O>(a:ClockAtom<H,O>,left:bool)->real {
    if left {a.left_mass*a.left_kernel} else {a.right_mass*a.right_kernel}
}
pub open spec fn clock_sum<H,O>(rows:Seq<ClockAtom<H,O>>,left:bool,
    test:spec_fn(H,O)->bool)->real decreases rows.len() {
    if rows.len()==0 {0real} else {
        let a=rows[0];
        (if test(a.state,a.outcome) {atom_mass(a,left)} else {0real})
            + clock_sum(rows.skip(1),left,test)
    }
}
// Sum positive directional excess. This is sharp for a test on the joint
// state and outcome when the table has one row per distinct atom.
pub open spec fn excess<H,O>(rows:Seq<ClockAtom<H,O>>,left:bool)->real decreases rows.len() {
    if rows.len()==0 {0real} else {
        let a=rows[0]; let x=atom_mass(a,left); let y=atom_mass(a,!left);
        x-smaller(x,y)+excess(rows.skip(1),left)
    }
}
pub proof fn dequeue_overlap<H,O>(rows:Seq<ClockAtom<H,O>>,left:bool,test:spec_fn(H,O)->bool)
    ensures clock_sum(rows,left,test)-clock_sum(rows,!left,test)<=excess(rows,left),
    decreases rows.len(),
{
    if rows.len()>0 {dequeue_overlap(rows.skip(1),left,test);}
}

// A deployment can certify a subdistribution at each state without
// estimating the full conditional law in either arm. Floors can be zero
// at uncharacterized states and outcomes. They are analysis witnesses.
pub type Floor<H,O>=spec_fn(H,O)->real;
pub open spec fn certified<H,O>(rows:Seq<ClockAtom<H,O>>,floor:Floor<H,O>)->bool
    decreases rows.len() {
    if rows.len()==0 {true} else {
        let a=rows[0]; let f=floor(a.state,a.outcome);
        &&& 0real<=a.left_mass && 0real<=a.right_mass
        &&& 0real<=f && f<=a.left_kernel && f<=a.right_kernel
        &&& certified(rows.skip(1),floor)
    }
}
pub open spec fn credit<H,O>(rows:Seq<ClockAtom<H,O>>,floor:Floor<H,O>)->real
    decreases rows.len() {
    if rows.len()==0 {0real} else {
        let a=rows[0];
        smaller(a.left_mass,a.right_mass)*floor(a.state,a.outcome)+credit(rows.skip(1),floor)
    }
}
pub proof fn floor_budget<H,O>(rows:Seq<ClockAtom<H,O>>,floor:Floor<H,O>,left:bool)
    requires certified(rows,floor),
    ensures excess(rows,left)+credit(rows,floor)<=clock_sum(rows,left,|h:H,o:O|true),
    decreases rows.len(),
{
    if rows.len()>0 {
        let a=rows[0]; let m=smaller(a.left_mass,a.right_mass); let f=floor(a.state,a.outcome);
        assert(m*f<=a.left_mass*a.left_kernel) by(nonlinear_arith)
            requires 0real<=m<=a.left_mass, 0real<=f<=a.left_kernel;
        assert(m*f<=a.right_mass*a.right_kernel) by(nonlinear_arith)
            requires 0real<=m<=a.right_mass, 0real<=f<=a.right_kernel;
        floor_budget(rows.skip(1),floor,left);
    }
}
pub proof fn certified_dequeue<H,O>(rows:Seq<ClockAtom<H,O>>,floor:Floor<H,O>,
    test:spec_fn(H,O)->bool,left:bool)
    requires certified(rows,floor), clock_sum(rows,left,|h:H,o:O|true)==1real,
    ensures clock_sum(rows,left,test)-clock_sum(rows,!left,test)<=1real-credit(rows,floor),
{
    floor_budget(rows,floor,left);
    dequeue_overlap(rows,left,test);
}

// Each factor is conditional on the whole preceding matched observation
// history. A terminal leaf includes the host's stop and addressed outcomes.
pub struct RatioStep { pub genuine:real, pub simulated:real, pub factor:real }
pub open spec fn local_ratios(s:Seq<RatioStep>)->bool decreases s.len() {
    s.len()==0 || ({
        let t=s[0];
        &&& 0real<=t.genuine<=1real && 0real<=t.simulated<=1real && t.factor>=1real
        &&& t.genuine<=t.factor*t.simulated && t.simulated<=t.factor*t.genuine
        &&& local_ratios(s.skip(1))
    })
}
pub open spec fn path_product(s:Seq<RatioStep>,which:Option<bool>)->real decreases s.len() {
    if s.len()==0 {1real} else {
        let t=s[0];
        (match which {Some(true)=>t.genuine,Some(false)=>t.simulated,None=>t.factor})
            *path_product(s.skip(1),which)
    }
}
pub proof fn stopped_ratio(s:Seq<RatioStep>,side:bool)
    requires local_ratios(s),
    ensures 0real<=path_product(s,Some(side))
        <=path_product(s,None)*path_product(s,Some(!side)), path_product(s,None)>=1real,
    decreases s.len(),
{
    if s.len()>0 {
        let t=s[0]; let tail=s.skip(1);
        stopped_ratio(tail,side);
        stopped_ratio(tail,!side);
        let x=if side {t.genuine} else {t.simulated};
        let y=if side {t.simulated} else {t.genuine};
        let a=path_product(tail,Some(side)); let b=path_product(tail,Some(!side));
        let r=path_product(tail,None);
        assert(0real<=x*a<= (t.factor*r)*(y*b)) by(nonlinear_arith)
            requires 0real<=x<=t.factor*y, 0real<=a<=r*b,
                     t.factor>=1real,r>=1real,0real<=y,0real<=b;
        assert(t.factor*r>=1real) by(nonlinear_arith) requires t.factor>=1real,r>=1real;
    }
}

// Rows may split a visible atom into several terminal paths provided the
// masses sum to the original laws and their observable labels are preserved.
pub open spec fn ratio_rows<H,O>(rows:Seq<ClockAtom<H,O>>,r:real)->bool decreases rows.len() {
    rows.len()==0 || ({
        let x=atom_mass(rows[0],true); let y=atom_mass(rows[0],false);
        &&& 0real<=x && 0real<=y && x<=r*y && y<=r*x
        &&& ratio_rows(rows.skip(1),r)
    })
}
pub proof fn ratio_overlap<H,O>(rows:Seq<ClockAtom<H,O>>,r:real,side:bool)
    requires r>=1real,ratio_rows(rows,r),
    ensures ({
        let a=clock_sum(rows,side,|h:H,o:O|true);
        let b=clock_sum(rows,!side,|h:H,o:O|true);
        (r+1real)*(a-excess(rows,side))>=a+b
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let x=atom_mass(rows[0],side); let y=atom_mass(rows[0],!side);
        let m=smaller(x,y);
        assert((r+1real)*m>=x+y) by(nonlinear_arith)
            requires m==if x<=y {x} else {y},x<=r*y,y<=r*x;
        let tail=rows.skip(1);
        ratio_overlap(tail,r,side);
        let a=clock_sum(tail,side,|h:H,o:O|true);
        let e=excess(tail,side);
        assert(clock_sum(rows,side,|h:H,o:O|true)==x+a);
        assert(clock_sum(rows,!side,|h:H,o:O|true)==y+clock_sum(tail,!side,|h:H,o:O|true));
        assert(excess(rows,side)==x-m+e);
        let b=clock_sum(tail,!side,|h:H,o:O|true);
        assert((r+1real)*(a-e)>=a+b);
        assert((r+1real)*((x+a)-(x-m+e))>=x+a+y+b) by(nonlinear_arith)
            requires (r+1real)*m>=x+y,(r+1real)*(a-e)>=a+b;
    } else {
        assert(clock_sum(rows,side,|h:H,o:O|true)==0real);
        assert(clock_sum(rows,!side,|h:H,o:O|true)==0real);
        assert(excess(rows,side)==0real);
        assert((r+1real)*0real==0real) by(nonlinear_arith);
    }
}
pub proof fn application_ratio<H,O>(rows:Seq<ClockAtom<H,O>>,r:real,side:bool,test:spec_fn(H,O)->bool)
    requires r>=1real,ratio_rows(rows,r),
        clock_sum(rows,true,|h:H,o:O|true)==1real,clock_sum(rows,false,|h:H,o:O|true)==1real,
    ensures (r+1real)*(clock_sum(rows,side,test)-clock_sum(rows,!side,test))<=r-1real,
{
    ratio_overlap(rows,r,side);
    dequeue_overlap(rows,side,test);
    let d=clock_sum(rows,side,test)-clock_sum(rows,!side,test);
    let e=excess(rows,side);
    assert((r+1real)*d<=r-1real) by(nonlinear_arith)
        requires r>=1real,d<=e,(r+1real)*(1real-e)>=2real;
}

pub open spec fn bounded_paths<H,O>(rows:Seq<ClockAtom<H,O>>,paths:Seq<Seq<RatioStep>>,r:real)->bool
    decreases rows.len() {
    rows.len()==paths.len() && (rows.len()==0 || ({
        let s=paths[0];
        &&& local_ratios(s) && path_product(s,None)<=r
        &&& atom_mass(rows[0],true)==path_product(s,Some(true))
        &&& atom_mass(rows[0],false)==path_product(s,Some(false))
        &&& bounded_paths(rows.skip(1),paths.skip(1),r)
    }))
}
pub proof fn path_catalog<H,O>(rows:Seq<ClockAtom<H,O>>,paths:Seq<Seq<RatioStep>>,r:real)
    requires bounded_paths(rows,paths,r),
    ensures ratio_rows(rows,r),
    decreases rows.len(),
{
    if rows.len()>0 {
        let s=paths[0];
        stopped_ratio(s,true); stopped_ratio(s,false);
        let x=path_product(s,Some(true)); let y=path_product(s,Some(false));
        let k=path_product(s,None);
        assert(x<=r*y && y<=r*x) by(nonlinear_arith)
            requires 0real<=x<=k*y,0real<=y<=k*x,k<=r;
        path_catalog(rows.skip(1),paths.skip(1),r);
    }
}
pub proof fn application_path_ratio<H,O>(rows:Seq<ClockAtom<H,O>>,paths:Seq<Seq<RatioStep>>,r:real,
    test:spec_fn(H,O)->bool)
    requires bounded_paths(rows,paths,r),r>=1real,
        clock_sum(rows,true,|h:H,o:O|true)==1real,clock_sum(rows,false,|h:H,o:O|true)==1real,
    ensures ({
        let d=clock_sum(rows,true,test)-clock_sum(rows,false,test);
        1real-r<=(r+1real)*d<=r-1real
    }),
{
    path_catalog(rows,paths,r);
    application_ratio(rows,r,true,test);
    application_ratio(rows,r,false,test);
    let d=clock_sum(rows,true,test)-clock_sum(rows,false,test);
    assert((r+1real)*(-d)==-((r+1real)*d)) by(nonlinear_arith);
}

// Raw observations with unbounded ratios (e.g. a role-specific failure)
// may be carried as separate residual rows with their original mass.
pub open spec fn valid_masses<H,O>(rows:Seq<ClockAtom<H,O>>)->bool decreases rows.len() {
    rows.len()==0 || (0real<=atom_mass(rows[0],true) && 0real<=atom_mass(rows[0],false)
                      && valid_masses(rows.skip(1)))
}
pub proof fn residual_test<H,O>(rows:Seq<ClockAtom<H,O>>,side:bool,test:spec_fn(H,O)->bool)
    requires valid_masses(rows),
    ensures 0real<=clock_sum(rows,side,test)<=clock_sum(rows,side,|h:H,o:O|true),
    decreases rows.len(),
{
    if rows.len()>0 {residual_test(rows.skip(1),side,test);}
}
pub proof fn partial_path_ratio<H,O>(good:Seq<ClockAtom<H,O>>,paths:Seq<Seq<RatioStep>>,
    rest:Seq<ClockAtom<H,O>>,r:real,side:bool,test:spec_fn(H,O)->bool)
    requires r>=1real,bounded_paths(good,paths,r),valid_masses(rest),
        clock_sum(good,true,|h:H,o:O|true)+clock_sum(rest,true,|h:H,o:O|true)==1real,
        clock_sum(good,false,|h:H,o:O|true)+clock_sum(rest,false,|h:H,o:O|true)==1real,
    ensures ({
        let d=clock_sum(good,side,test)+clock_sum(rest,side,test)
            -clock_sum(good,!side,test)-clock_sum(rest,!side,test);
        (r+1real)*d<=r-1real+clock_sum(rest,true,|h:H,o:O|true)+clock_sum(rest,false,|h:H,o:O|true)
    }),
{
    path_catalog(good,paths,r); ratio_overlap(good,r,side); dequeue_overlap(good,side,test);
    residual_test(rest,side,test); residual_test(rest,!side,test);
    let a=clock_sum(good,side,|h:H,o:O|true); let b=clock_sum(good,!side,|h:H,o:O|true);
    let u=clock_sum(rest,side,|h:H,o:O|true); let v=clock_sum(rest,!side,|h:H,o:O|true);
    let d=clock_sum(good,side,test)+clock_sum(rest,side,test)
        -clock_sum(good,!side,test)-clock_sum(rest,!side,test);
    let e=excess(good,side);
    assert((r+1real)*d<=r-1real+u+v) by(nonlinear_arith)
        requires d<=e+u,(r+1real)*(a-e)>=a+b,a+u==1real,b+v==1real,r>=1real;
}

// Two exact return ticks after an agreed ready bit. Both kernels give
// the same two ticks positive probability; a receiver can test the later one.
pub proof fn two_tick_ratio(gate:nat)
    ensures ({
        let lo=ClockAtom{state:true,outcome:gate,left_mass:1real,right_mass:1real,
            left_kernel:1real/3real,right_kernel:2real/3real};
        let hi=ClockAtom{state:true,outcome:gate+1,left_mass:1real,right_mass:1real,
            left_kernel:2real/3real,right_kernel:1real/3real};
        let rows=seq![lo,hi];
        let paths=seq![seq![RatioStep{genuine:lo.left_kernel,simulated:lo.right_kernel,factor:2real}],
                       seq![RatioStep{genuine:hi.left_kernel,simulated:hi.right_kernel,factor:2real}]];
        let later=|bit:bool,t:nat| t>gate;
        &&& bounded_paths(rows,paths,2real)
        &&& clock_sum(rows,true,|h:bool,t:nat|true)==1real
        &&& clock_sum(rows,false,|h:bool,t:nat|true)==1real
        &&& clock_sum(rows,true,later)-clock_sum(rows,false,later)==1real/3real
    }),
{
    reveal_with_fuel(bounded_paths,3); reveal_with_fuel(clock_sum,3);
    reveal_with_fuel(local_ratios,2); reveal_with_fuel(path_product,2);
}

// Native successful ancillary writes with no compat header or copy fault.
// A missing header and an emitted header carrying zero payload are distinct.
pub struct ControlWrite { pub prefix:Option<int>,pub used:int,pub truncated:bool }
pub open spec fn smaller_len(a:int,b:int)->int {if a<b {a} else {b}}
pub open spec fn control_write(room:int,payload:int)->ControlWrite {
    if room<16 {ControlWrite{prefix:None,used:0,truncated:true}}
    else {ControlWrite{
        prefix:Some(smaller_len(room-16,payload)),
        used:smaller_len(room,16+8*((payload+7)/8)),
        truncated:room<16+payload,
    }}
}
pub struct ControlLayout {
    pub stamp:Option<int>,pub ids:Option<int>,pub used:int,pub ctrunc:bool,
}
pub open spec fn control_layout(room:int,stamp:bool)->ControlLayout {
    let first=if stamp {control_write(room,16)}
        else {ControlWrite{prefix:None,used:0,truncated:false}};
    let ids=control_write(room-first.used,12);
    ControlLayout{stamp:first.prefix,ids:ids.prefix,used:first.used+ids.used,
                  ctrunc:first.truncated || ids.truncated}
}
pub proof fn ordinary_control_layout(room:int,stamp:bool)
    requires room>=0,
    ensures ({
        let l=control_layout(room,stamp);
        let base=if stamp {32int} else {0int};
        &&& l.stamp==(if stamp && room>=16 {Some(smaller_len(room-16,16))} else {None})
        &&& l.ids==(if room>=base+16 {Some(smaller_len(room-base-16,12))} else {None})
        &&& l.ctrunc==(room<base+28)
        &&& l.used==(if room<16 {0int} else if stamp && room<48 {smaller_len(room,32)}
                     else {smaller_len(room,base+32)})
    }),
{}

// Once both required headers and payloads fit, put_cmsg leaves the last
// zero through four alignment bytes in the returned region untouched.
pub proof fn control_padding(room:int,stamp:bool)
    requires room>=(if stamp {60int} else {28int}),
    ensures ({
        let end=if stamp {60int} else {28int};
        let l=control_layout(room,stamp);
        &&& !l.ctrunc && l.ids==Some(12int)
        &&& l.used-end==smaller_len(room-end,4)
        &&& 0<=l.used-end<=4
    }),
{
    ordinary_control_layout(room,stamp);
}

// At a matched observation the control room is the host's own argument.
// The remaining history may include pending calls, exact clocks, failures,
// the returned payload values, the recipient and prior MSG_CTRUNC state.
pub proof fn control_layout_test<H>(h:H,k:H,room:int,stamp:bool,a:ControlLayout,b:ControlLayout,
    test:spec_fn(H,ControlLayout)->bool)
    requires a==control_layout(room,stamp),b==control_layout(room,stamp),
    ensures test(h,a)!=test(k,b) ==> h!=k,
{}

// Linux x86-64 SCM_CREDENTIALS carries pid_t, uid_t, gid_t in that order.
// Only for a qualified sender and the receiver's actual ID namespace.
pub struct SenderIds { pub pid:u32,pub uid:u32,pub gid:u32 }
pub open spec fn le_id(v:u32)->Seq<u8> {
    seq![v as u8,(v>>8) as u8,(v>>16) as u8,(v>>24) as u8]
}
pub open spec fn credential_bytes(c:SenderIds)->Seq<u8> {le_id(c.pid)+le_id(c.uid)+le_id(c.gid)}
pub open spec fn cred_prefix(c:SenderIds,n:int)->Seq<u8> {credential_bytes(c).subrange(0,n)}
// k is the number of consecutive leading ID fields already public at this
// observation (0 through 3). Keep n and the copied bytes beyond those fields.
pub open spec fn credential_cut(k:int,n:int)->int {if 4*k<n {4*k} else {n}}
pub open spec fn credential_tail(c:SenderIds,k:int,n:int)->Seq<u8> {
    credential_bytes(c).subrange(credential_cut(k,n),n)
}
pub proof fn qualified_credential_prefix(actual:SenderIds,public:SenderIds,k:int,n:int)
    requires 0<=k<=3,0<=n<=12,
        k>=1 ==> actual.pid==public.pid, k>=2 ==> actual.uid==public.uid, k>=3 ==> actual.gid==public.gid,
    ensures cred_prefix(actual,n)==cred_prefix(public,credential_cut(k,n))+credential_tail(actual,k,n),
        n<=4*k ==> credential_tail(actual,k,n).len()==0,
{
    let cut=credential_cut(k,n);
    assert(cred_prefix(actual,cut) =~= cred_prefix(public,cut)) by {
        assert forall|i:int| 0<=i<cut implies
            #[trigger] cred_prefix(actual,cut)[i]==cred_prefix(public,cut)[i] by {
            if i<4 {} else if i<8 {} else {}
        }
    }
    assert(cred_prefix(actual,n) =~= cred_prefix(actual,cut)+credential_tail(actual,k,n));
}

// Under a matched legally available history, length and retained tail,
// the exact reconstructed bytes have conditional likelihood factor one.
pub proof fn credential_step(s:Seq<RatioStep>,public:SenderIds,k:int,n:int,tail:Seq<u8>,seen:Seq<u8>)
    requires local_ratios(s),0<=k<=3,0<=n<=12,
    ensures ({
        let p=if seen==cred_prefix(public,credential_cut(k,n))+tail {1real} else {0real};
        let with_copy=seq![RatioStep{genuine:p,simulated:p,factor:1real}]+s;
        &&& local_ratios(with_copy)
        &&& path_product(with_copy,None)==path_product(s,None)
        &&& path_product(with_copy,Some(true))==p*path_product(s,Some(true))
        &&& path_product(with_copy,Some(false))==p*path_product(s,Some(false))
    }),
{
    let p=if seen==cred_prefix(public,credential_cut(k,n))+tail {1real} else {0real};
    let t=RatioStep{genuine:p,simulated:p,factor:1real};
    let with_copy=seq![t]+s;
    assert(with_copy.skip(1) =~= s);
    assert(with_copy[0]==t);
    assert(0real<=p<=1real);
    assert(local_ratios(with_copy));
    assert(path_product(with_copy,None)==1real*path_product(s,None));
    assert(path_product(with_copy,Some(true))==p*path_product(s,Some(true)));
    assert(path_product(with_copy,Some(false))==p*path_product(s,Some(false)));
}

// On shared public state a common clock kernel preserves the overlapping
// state mass for each outcome, even with unequal prefix probabilities.
pub proof fn common_atom<H,O>(a:ClockAtom<H,O>)
    requires a.left_kernel==a.right_kernel, a.left_kernel>=0real,
    ensures smaller(atom_mass(a,true),atom_mass(a,false))
        ==smaller(a.left_mass,a.right_mass)*a.left_kernel,
{
    if a.left_mass<=a.right_mass {
        assert(a.left_mass*a.left_kernel<=a.right_mass*a.left_kernel) by(nonlinear_arith)
            requires a.left_mass<=a.right_mass, a.left_kernel>=0real;
    } else {
        assert(a.right_mass*a.left_kernel<=a.left_mass*a.left_kernel) by(nonlinear_arith)
            requires a.right_mass<=a.left_mass, a.left_kernel>=0real;
    }
}

// H includes the actual ancillary packet stamp when it is delivered. Use
// the public gate as monotonic reference. The kernel can have different
// enqueue, dequeue and return delays behind the same observed total.
pub struct Delays {pub to_stamp:nat,pub to_queue:nat,pub to_read:nat,pub to_sample:nat}
pub type Stages<H>=spec_fn(ClockState<H>,nat)->Delays;
pub open spec fn elapsed(d:Delays)->nat { d.to_stamp+d.to_queue+d.to_read+d.to_sample }
pub open spec fn whole<H>(parts:Stages<H>)->ClockLaw<H> {
    |s:ClockState<H>,z:nat| elapsed(parts(s,z))
}
pub proof fn same_total<H>(left:Rate<H>,right:Rate<H>,seeds:Seq<Seed>,a:Stages<H>,b:Stages<H>,
    test:spec_fn((H,Observation))->bool,eps:real)
    requires forall|i:int| 0<=i<seeds.len() ==> 0real<=#[trigger] seeds[i].1,
        forall|s:ClockState<H>,z:nat| elapsed(#[trigger] a(s,z))==elapsed(b(s,z)),
        forall|f:StateTest<H>| -eps<=#[trigger] left(f)-right(f)<=eps,
    ensures ({
        let gap=sampled(left,seeds,whole(a),test)-sampled(right,seeds,whole(b),test);
        -(weight(seeds)*eps)<=gap<=weight(seeds)*eps
    }),
{
    assert(whole(a)=~=whole(b));
    common_clock(left,right,seeds,whole(a),test,eps);
}

// Positive signed nanosecond input on the pinned x86-64 conversion path.
pub open spec fn native_seconds(t:int)->int {
    (((t/512)*19342813113834067)/18446744073709551616)/2048
}
pub proof fn exact_timespec(t:int)
    requires 0<t<=9223372036854775807int,
    ensures native_seconds(t)==t/1000000000,
        t-native_seconds(t)*1000000000==t%1000000000,
{
    let sec=t/1000000000;
    let y=t/512;
    assert(sec*1953125<=y<(sec+1)*1953125);
    assert(y*19342813113834067>=sec*37778931862957161709568);
    assert(y*19342813113834067<(sec+1)*37778931862957161709568);
}

// With all eight seconds bytes present, m is 256 to the number of
// nanoseconds bytes available, including m=1 for an empty suffix.
pub open spec fn timestamp_prefix(t:int,m:int)->(int,int) {
    let sec=native_seconds(t);
    (sec,(t-sec*1000000000)%m)
}
pub proof fn twelve_bytes(t:int)
    requires 0<t<=9223372036854775807int,
    ensures ({
        let (sec,low)=timestamp_prefix(t,4294967296);
        &&& sec*1000000000+low==t
        &&& 0<=low<1000000000
    }),
{
    exact_timespec(t);
}

// A public interval shorter than one wrap identifies the full sampled
// clock from the low bytes of a little-endian report field at this stop.
pub proof fn report_clock_prefix(t:int,m:int,lo:int,hi:int)
    requires m>0,lo<=t<=hi,hi-lo<m,
    ensures lo+(t%m-lo)%m==t,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t,m);
    let rem=t%m;
    let q=t/m;
    assert(rem-lo==(0-q)*m+(t-lo)) by(nonlinear_arith)
        requires t==m*q+rem;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(rem-lo,m,0-q,t-lo);
}

// lo and hi are bounds on the nanosecond field available at this stop.
pub proof fn complete_prefix(t:int,m:int,lo:int,hi:int)
    requires 0<t<=9223372036854775807int, m>0, 0<=lo<=t%1000000000<=hi,
        hi-lo<m,
    ensures ({
        let (sec,low)=timestamp_prefix(t,m);
        sec*1000000000+lo+(low-lo)%m==t
    }),
{
    exact_timespec(t);
    report_clock_prefix(t%1000000000,m,lo,hi);
}

// Track only complete timestamps identified by public history as belonging
// to one epoch's packet. H carries every other field, including exact call
// times and all unqualified or ambiguous ancillary data.
pub type StampRow<H>=(H,Option<int>);
pub type StampCode<H>=(H,Option<Option<int>>);
pub open spec fn first_stamp(old:Option<int>,seen:Option<int>)->Option<int> {
    if old.is_some() {old} else {seen}
}
pub open spec fn stable_stamps<H>(old:Option<int>,rows:Seq<StampRow<H>>)->bool decreases rows.len() {
    if rows.len()==0 {true} else {
        let seen=rows[0].1;
        &&& (old.is_some() && seen.is_some() ==> old==seen)
        &&& stable_stamps(first_stamp(old,seen),rows.skip(1))
    }
}
pub open spec fn encode_stamps<H>(old:Option<int>,rows:Seq<StampRow<H>>)->Seq<StampCode<H>>
    decreases rows.len() {
    if rows.len()==0 {seq![]} else {
        let (h,seen)=rows[0];
        let code=if seen.is_none() {None} else if old.is_some() {Some(None)} else {Some(seen)};
        seq![(h,code)]+encode_stamps(first_stamp(old,seen),rows.skip(1))
    }
}
pub open spec fn decode_stamps<H>(old:Option<int>,rows:Seq<StampCode<H>>)->Seq<StampRow<H>>
    decreases rows.len() {
    if rows.len()==0 {seq![]} else {
        let (h,code)=rows[0];
        let seen=match code {None=>None,Some(None)=>old,Some(first)=>first};
        seq![(h,seen)]+decode_stamps(first_stamp(old,seen),rows.skip(1))
    }
}
pub proof fn replay_stamps<H>(old:Option<int>,rows:Seq<StampRow<H>>)
    requires stable_stamps(old,rows),
    ensures decode_stamps(old,encode_stamps(old,rows))==rows,
    decreases rows.len(),
{
    if rows.len()>0 {
        let coded=encode_stamps(old,rows);
        let next=first_stamp(old,rows[0].1);
        assert(coded.skip(1) =~= encode_stamps(next,rows.skip(1)));
        replay_stamps(next,rows.skip(1));
        assert(seq![rows[0]]+rows.skip(1) =~= rows);
    }
}
pub proof fn stopped_stamp_test<H>(rows:Seq<StampRow<H>>,test:spec_fn(Seq<StampRow<H>>)->bool)
    requires stable_stamps(None,rows),
    ensures test(decode_stamps(None,encode_stamps(None,rows)))==test(rows),
{
    replay_stamps(None,rows);
}

// The earlier stop already exposed sec and low. Neither the subsequent
// full timestamp nor an analysis-only clock bracket is simulator input.
pub proof fn replay_after_prefix<H>(t:int,m:int,lo:int,hi:int,rows:Seq<StampRow<H>>)
    requires 0<t<=9223372036854775807int, m>0, 0<=lo<=t%1000000000<=hi,
        hi-lo<m, stable_stamps(Some(t),rows),
    ensures ({
        let (sec,low)=timestamp_prefix(t,m);
        let recovered=Some(sec*1000000000+lo+(low-lo)%m);
        decode_stamps(recovered,encode_stamps(Some(t),rows))==rows
    }),
{
    complete_prefix(t,m,lo,hi);
    replay_stamps(Some(t),rows);
}
pub proof fn eleven_bytes_ambiguous()
    ensures timestamp_prefix(1000000001,16777216)==timestamp_prefix(1016777217,16777216),
        timestamp_prefix(1000000001,4294967296)!=timestamp_prefix(1016777217,4294967296),
{
    exact_timespec(1000000001);
    exact_timespec(1016777217);
}

// Any test of a retained packet field is already a test of the delivered
// pair. Post-read clock jitter of any kind cannot remove this distinction.
pub proof fn retain_stamp<H>(s:ClockState<H>,z:nat,law:ClockLaw<H>,test:spec_fn(H)->bool)
    ensures before_sample(law,z,|out:(H,Observation)| test(out.0))(s)==test(s.0),
{}

// L is the functionality's existing release. The simulator stores its first
// cutoff disclosure privately. Receipt credentials do not authorize a new bit.
pub open spec fn propose<M,A,T,D>(p:j::Propose<M,A,T,D>)->j::Propose<(M,Option<bool>),A,T,D> {
    |st:(M,Option<bool>),a:A,t:T| p(st.0,a,t)
}
pub open spec fn publish<M,A,D,L,T,O>(b:j::Publish<M,A,D,L,T,Base<O>>,cut:spec_fn(L)->Option<bool>)
    ->j::Publish<(M,Option<bool>),A,D,L,T,View<O>> {
    |st:(M,Option<bool>),a:A,d:D,l:L,t:T| {
        let (m,o)=b(st.0,a,d,l,t);
        let bit=remember(st.1,cut(l));
        ((m,bit),(o,payload(o.1,bit)))
    }
}

// actual_bit gives the authenticated address's frozen value for analysis.
// It never enters the simulator. The original world has to establish that
// its actual bytes are sourced, independently of the ideal simulation.
pub open spec fn physical<S,C,A,O,U>(w:j::World<S,C,View<O>,U,A>,auth:spec_fn(S,C,A)->bool,
    e:j::Env<View<O>,U>,f:j::Host<View<O>,A>,s:S,h:j::History<View<O>>,lc:Seq<C>)->bool decreases lc.len() {
    if lc.len()==0 || e(h).is_none() {true} else {
        let cmd=e(h).unwrap();let a=f(j::host_history(h),cmd.1);
        let (next,row)=j::advance(w,f,s,h,cmd,lc[0]);
        row.public.1==payload(row.public.0.1,Some(auth(s,lc[0],a))) &&
            physical(w,auth,e,f,next,h.push(row),lc.skip(1))
    }
}

pub open spec fn remaining<S,C,F,M,H,T,K,D,L,O,U>(w:j::World<S,C,View<O>,U,H>,
    auth:spec_fn(S,C,H)->bool,p:j::Propose<M,H,T,D>,fun:j::Functionality<F,U,H,D,K,L>,
    b:j::Publish<M,H,D,L,T,Base<O>>,cut:spec_fn(L)->Option<bool>,e:j::Env<View<O>,U>,f:j::Host<View<O>,H>,
    s:S,fs:F,ms:M,old:Option<bool>,h:j::History<View<O>>,lc:Seq<C>,rc:Seq<(K,T)>)->bool decreases lc.len() {
    if e(h).is_none() {true} else if lc.len()==0 || rc.len()==0 {lc.len()==rc.len()} else {
        let cmd=e(h).unwrap();let a=f(j::host_history(h),cmd.1);
        let (next,row)=j::advance(w,f,s,h,cmd,lc[0]);
        let (k,t)=rc[0];let directive=p(ms,a,t);
        let (fs1,l,private)=fun(fs,cmd.0,a,directive,k);
        let (ms1,o)=b(ms,a,directive,l,t);let bit=remember(old,cut(l));
        &&& row.public.0==o && row.private==private
        &&& o.1 ==> bit==Some(auth(s,lc[0],a))
        &&& remaining(w,auth,p,fun,b,cut,e,f,next,fs1,ms1,bit,h.push(row),lc.skip(1),rc.skip(1))
    }
}

pub proof fn replay<S,C,F,M,H,T,K,D,L,O,U>(w:j::World<S,C,View<O>,U,H>,
    auth:spec_fn(S,C,H)->bool,p:j::Propose<M,H,T,D>,fun:j::Functionality<F,U,H,D,K,L>,
    b:j::Publish<M,H,D,L,T,Base<O>>,cut:spec_fn(L)->Option<bool>,e:j::Env<View<O>,U>,f:j::Host<View<O>,H>,
    s:S,fs:F,ms:M,old:Option<bool>,h:j::History<View<O>>,lc:Seq<C>,rc:Seq<(K,T)>)
    requires physical(w,auth,e,f,s,h,lc),remaining(w,auth,p,fun,b,cut,e,f,s,fs,ms,old,h,lc,rc),
    ensures j::run(w,e,f,s,h,lc)==
        j::run(j::ideal(propose(p),fun,publish(b,cut)),e,f,(fs,(ms,old)),h,rc),
    decreases lc.len(),
{
    if lc.len()>0 && rc.len()>0 && e(h).is_some() {
        let cmd=e(h).unwrap();let a=f(j::host_history(h),cmd.1);
        let (next,row)=j::advance(w,f,s,h,cmd,lc[0]);
        let (k,t)=rc[0];let directive=p(ms,a,t);
        let (fs1,l,private)=fun(fs,cmd.0,a,directive,k);
        let (ms1,o)=b(ms,a,directive,l,t);let bit=remember(old,cut(l));
        replay(w,auth,p,fun,b,cut,e,f,next,fs1,ms1,bit,h.push(row),lc.skip(1),rc.skip(1));
    }
}
}
