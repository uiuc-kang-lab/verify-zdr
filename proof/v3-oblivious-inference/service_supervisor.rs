//! An admitted service request arms independent absolute-time opportunities.
//! The model separates the selector's acquire load from the worker's sampled
//! eligibility and release store. Actual syscall timing and scheduling remain
//! inputs; the projected rows cover only the two gates and the selector.
use crate::{read_private_prefix as poll,readiness_checkpoint as checkpoint,response_preparation as response};
use crate::read_risk as risk;
use confined_inference::v3_wire as wire;
use date_boundary::{composition,effects::{self,Io},Completion,Gate,noise_nk::{Channel,Primitives},operations as op};
#[cfg(verus_keep_ghost)]
use date_boundary::{composition::Transport,freshness::Nonces};
use vstd::prelude::*;

verus! {
pub open spec fn poll_at(base:nat)->nat {base+180000000000}
pub open spec fn cutoff(base:nat)->nat {base+181000000000}

pub enum Wait { Off, Sleeping, Woke, Failed }
pub enum Sleep { Interrupted, Woke, Failed }
pub enum Event {
    PollWait(Sleep), PollCall, PollReturn(i32,u16), PollPanic,
    ResponseWait(Sleep), ResponseJoinFailure, Select,
}
pub struct Row { pub at:nat, pub event:Event }
pub enum Step {
    Public(Row),
    // These steps refer to the single enrolled protected worker only.
    Store(Seq<u8>), Clock(Option<nat>), Mark,
}
pub struct Control {
    pub base:nat, pub installed:bool, pub poll:Wait, pub called:bool, pub result:Option<(i32,u16)>,
    pub response:Wait, pub selected:bool, pub rows:Seq<Row>,
}
pub struct Slot { pub body:Option<Seq<u8>>, pub clocked:bool, pub timely:bool, pub ready:bool }
pub struct State { pub control:Control, pub slot:Slot, pub picked:Option<Option<Seq<u8>>> }

// Arming prerequisites include full request read, sampled monotonic origin,
// checked target arithmetic and installation. Separate flags permit partial
// setup failure on implementations which have already started a waiter.
pub open spec fn initial(base:nat,poll:bool,response:bool)->State {
    State{control:Control{base,installed:poll && response,poll:if poll {Wait::Sleeping}else{Wait::Off},called:false,result:None,
        response:if response {Wait::Sleeping}else{Wait::Off},selected:false,rows:seq![]},
        slot:Slot{body:None,clocked:false,timely:false,ready:false},picked:None}
}
pub open spec fn wake(w:Sleep)->Wait {
    match w {Sleep::Interrupted=>Wait::Sleeping,Sleep::Woke=>Wait::Woke,Sleep::Failed=>Wait::Failed}
}
pub open spec fn applies(c:Control,r:Row)->bool {
    match r.event {
        Event::PollWait(w)=>c.poll==Wait::Sleeping && (!(w is Woke) || r.at>=poll_at(c.base)),
        Event::PollCall=>c.poll==Wait::Woke && !c.called && r.at>=poll_at(c.base),
        Event::PollReturn(_,_)=>c.poll==Wait::Woke && c.called && c.result.is_none() && r.at>=poll_at(c.base),
        Event::PollPanic=>c.poll!=Wait::Off && c.poll!=Wait::Failed && c.result.is_none(),
        Event::ResponseWait(w)=>c.response==Wait::Sleeping && (!(w is Woke) || r.at>=cutoff(c.base)),
        Event::ResponseJoinFailure=>c.installed && !c.selected && c.response!=Wait::Failed,
        Event::Select=>c.installed && c.response==Wait::Woke && !c.selected && r.at>=cutoff(c.base),
    }
}
pub open spec fn public_step(c:Control,r:Row)->Control {
    if !applies(c,r) {c} else {
        let next=Control{rows:c.rows.push(r),..c};
        match r.event {
            Event::PollWait(w)=>Control{poll:wake(w),..next},
            Event::PollCall=>Control{called:true,..next},
            Event::PollReturn(ret,mask)=>Control{result:Some((ret,mask)),..next},
            Event::PollPanic=>Control{poll:Wait::Failed,..next},
            Event::ResponseWait(w)=>Control{response:wake(w),..next},
            Event::ResponseJoinFailure=>Control{response:Wait::Failed,..next},
            Event::Select=>Control{selected:true,..next},
        }
    }
}
// None also covers a stopped callback before a result or terminal failure.
pub open spec fn cancelled(c:Control)->Option<bool> {
    if !c.installed {Some(true)} else if c.result.is_some() {Some(!poll::permits_text(c.result))}
    else if c.poll==Wait::Failed {Some(true)} else {None}
}
pub open spec fn step(s:State,e:Step)->State {
    let x=s.slot;
    match e {
        Step::Public(r)=>{
            let selected=r.event==Event::Select && applies(s.control,r);
            State{control:public_step(s.control,r),
                picked:if selected {Some(if x.ready {x.body} else {None})} else {s.picked},..s}
        },
        Step::Store(b) if x.body.is_none() && b.len()==16 =>
            State{slot:Slot{body:Some(b),..x},..s},
        Step::Clock(stamp) if x.body.is_some() && !x.clocked =>
            State{slot:Slot{clocked:true,timely:stamp matches Some(t) && t<cutoff(s.control.base),..x},..s},
        Step::Mark if x.timely=>State{slot:Slot{ready:true,..x},..s},
        _=>s,
    }
}
pub open spec fn run(s:State,events:Seq<Step>)->State decreases events.len() {
    if events.len()==0 {s} else {step(run(s,events.drop_last()),events.last())}
}
pub open spec fn opportunities(events:Seq<Step>)->Seq<Row> decreases events.len() {
    if events.len()==0 {seq![]} else {
        let prev=opportunities(events.drop_last());
        match events.last() {Step::Public(r)=>prev.push(r),_=>prev}
    }
}
pub open spec fn controller(c:Control,rows:Seq<Row>)->Control decreases rows.len() {
    if rows.len()==0 {c} else {public_step(controller(c,rows.drop_last()),rows.last())}
}
pub proof fn projection(s:State,events:Seq<Step>)
    ensures run(s,events).control==controller(s.control,opportunities(events)),
    decreases events.len(),
{
    if events.len()>0 {
        let p=events.drop_last();
        projection(s,p);
        if let Step::Public(r)=events.last() {
            assert(opportunities(events).drop_last() =~= opportunities(p));
        }
    }
}
// The projection includes the full poll result, errors, and timestamps.
// Actual transport contents and separately observed worker activity remain
// outside this projection and must be accounted for in the joint game.
pub proof fn matched_stops(s:State,t:State,l:Seq<Step>,r:Seq<Step>)
    requires s.control==t.control,opportunities(l)==opportunities(r),
    ensures run(s,l).control==run(t,r).control,cancelled(run(s,l).control)==cancelled(run(t,r).control),
{projection(s,l);projection(t,r);}

// A partial coupling can pair arbitrary stopped traces without equating
// their protected steps. Credit each paired unit only when its entire
// opportunity sequence matches; all unassigned mass remains in the bound.
pub proof fn gate_test_bound(s:State,t:State,test:spec_fn(Control)->bool,
    left:spec_fn(nat)->Seq<Step>,right:spec_fn(nat)->Seq<Step>,
    a:nat,b:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    m:nat,w:spec_fn(nat)->real,li:spec_fn(nat)->nat,ri:spec_fn(nat)->nat)
    requires s.control==t.control,risk::sum(a,p)==1real,risk::sum(b,q)==1real,
        forall|i:nat|i<a ==> risk::projected_mass(m,w,li,i)<=#[trigger] p(i),
        forall|i:nat|i<b ==> risk::projected_mass(m,w,ri,i)<=#[trigger] q(i),
        forall|k:nat|k<m ==> 0real<=#[trigger] w(k) && li(k)<a && ri(k)<b,
    ensures ({
        let x=|i:nat|if test(run(s,left(i)).control) {1real} else {0real};
        let y=|i:nat|if test(run(t,right(i)).control) {1real} else {0real};
        let credit=|k:nat|if opportunities(left(li(k)))==opportunities(right(ri(k))) {1real} else {0real};
        let gap=risk::avg(a,p,x)-risk::avg(b,q,y);
        let bound=1real-risk::avg(m,w,credit);
        -bound<=gap<=bound
    })
{
    let x=|i:nat|if test(run(s,left(i)).control) {1real} else {0real};
    let y=|i:nat|if test(run(t,right(i)).control) {1real} else {0real};
    let credit=|k:nat|if opportunities(left(li(k)))==opportunities(right(ri(k))) {1real} else {0real};
    let cost=|k:nat|1real-credit(k);
    assert forall|k:nat|k<m implies 0real<=#[trigger] w(k) && li(k)<a && ri(k)<b &&
        -cost(k)<=x(li(k))-y(ri(k))<=cost(k) by {
        if credit(k)==1real {matched_stops(s,t,left(li(k)),right(ri(k)));}
    }
    risk::transport_bound(a,b,m,p,q,w,li,ri,x,y,cost);
    assert((|k:nat|1real-cost(k)) =~= credit);
}

// At a common host stop one arm may have woken and issued its poll, while
// the other still sleeps. Both waiters respect the same absolute target.
// A single simulator with the same permitted pre-receipt inputs has a
// single probability q of reporting a poll call by this stop.
pub proof fn poll_opportunity_witness(base:nat,q:real)
    requires 0real<=q<=1real,
    ensures ({
        let initial_state=initial(base,true,true);
        let at=poll_at(base);
        let wake=Row{at,event:Event::PollWait(Sleep::Woke)};
        let call=Row{at,event:Event::PollCall};
        let awake=step(initial_state,Step::Public(wake));
        let issued=step(awake,Step::Public(call));
        &&& applies(initial_state.control,wake) && applies(awake.control,call)
        &&& !initial_state.control.called && issued.control.called
        &&& initial_state.picked.is_none() && issued.picked.is_none()
        &&& initial_state.slot==issued.slot && at<cutoff(base)
        &&& ({
            let sleeping_mass=if initial_state.control.called {1real}else{0real};
            let issued_mass=if issued.control.called {1real}else{0real};
            issued_mass-sleeping_mass==1real &&
                (q-sleeping_mass>=1real/2real || issued_mass-q>=1real/2real)
        })
    })
{}

// More generally, if the same pre-receipt test occurs with probabilities
// p0,p1 on two secret inputs, each within eps of one simulator's q, then
// their measured or proved separation imposes a lower bound on eps.
pub proof fn common_pre_receipt_test(p0:real,p1:real,q:real,eps:real)
    requires -eps<=p0-q<=eps,-eps<=p1-q<=eps,
    ensures p1-p0<=2real*eps,p0-p1<=2real*eps,
{}

// Each arm may perform a different finite private-worker prefix before the
// next public dispatch. A public policy may stop or choose a different OS
// opportunity after inspecting any earlier gate observation.
pub type Policy = spec_fn(nat,Control)->Option<Row>;
pub type Worker = spec_fn(nat,State)->Seq<Step>;
pub open spec fn private_only(w:Worker)->bool {
    forall|n:nat,s:State| opportunities(#[trigger] w(n,s)).len()==0
}
pub open spec fn adaptive(s:State,n:nat,policy:Policy,worker:Worker)->State decreases n {
    if n==0 {s} else {
        let t=run(s,worker(n,s));
        match policy(n,t.control) {
            None=>t,
            Some(r)=>adaptive(step(t,Step::Public(r)),(n-1) as nat,policy,worker),
        }
    }
}
pub proof fn adaptive_stops(s:State,t:State,n:nat,p:Policy,l:Worker,r:Worker)
    requires s.control==t.control,private_only(l),private_only(r)
    ensures adaptive(s,n,p,l).control==adaptive(t,n,p,r).control
    decreases n
{
    if n>0 {
        let x=run(s,l(n,s));let y=run(t,r(n,t));
        projection(s,l(n,s));projection(t,r(n,t));
        if let Some(row)=p(n,x.control) {
            adaptive_stops(step(x,Step::Public(row)),step(y,Step::Public(row)),(n-1) as nat,p,l,r);
        }
    }
}

pub open spec fn valid(s:State)->bool {
    &&& s.slot.ready ==> s.slot.timely
    &&& s.slot.timely ==> s.slot.clocked && s.slot.body.is_some()
    &&& s.slot.body matches Some(b) ==> b.len()==16
    &&& s.picked.is_some()==s.control.selected
    &&& s.picked matches Some(Some(b)) ==> s.slot.ready && s.slot.body==Some(b)
}
pub proof fn stable(s:State,events:Seq<Step>)
    requires valid(s)
    ensures valid(run(s,events)),s.picked.is_some() ==> run(s,events).picked==s.picked,
    decreases events.len(),
{
    if events.len()>0 {
        let p=events.drop_last();stable(s,p);
        let t=run(s,p);let e=events.last();
        assert(valid(step(t,e)));
    }
}
pub proof fn exact_take(s:State,at:nat)
    requires valid(s),s.control.installed,s.control.response==Wait::Woke,!s.control.selected,at>=cutoff(s.control.base)
    ensures ({
        let r=Row{at,event:Event::Select};let t=step(s,Step::Public(r));
        &&& t.picked==Some(if s.slot.ready {s.slot.body} else {None})
        &&& t.control.rows==s.control.rows.push(r)
    })
{}
pub proof fn cutoff_race(base:nat,stamp:Option<nat>,body:Seq<u8>,mark_first:bool)
    requires body.len()==16
    ensures ({
        let s=initial(base,true,true);
        let a=step(step(s,Step::Store(body)),Step::Clock(stamp));
        let wake=Step::Public(Row{at:cutoff(base),event:Event::ResponseWait(Sleep::Woke)});
        let select=Step::Public(Row{at:cutoff(base),event:Event::Select});
        let b=if mark_first {step(step(step(a,Step::Mark),wake),select)}
            else {step(step(step(a,wake),select),Step::Mark)};
        b.picked==Some(if mark_first && (stamp matches Some(t) && t<cutoff(base)) {Some(body)}else{None})
    })
{}

pub open spec fn sentinel()->Seq<u8> {Seq::new(16,|_:int|0u8)}

pub proof fn disjoint(weights:Seq<f32>,request:Seq<u8>,b:Seq<u8>,stop:bool)
    ensures !checkpoint::qualifying(sentinel()),!wire::decodable_reply(sentinel()),
        !wire::genuine(weights,request,sentinel(),stop),
        wire::genuine(weights,request,b,stop) ==> b!=sentinel() && wire::word_at(b,0)==wire::ANSWER,
        wire::genuine(weights,request,b,true) ==> checkpoint::qualifying(b) && !wire::decodable_reply(b),
        weights.len()>=155582464 && wire::genuine(weights,request,b,stop) ==> checkpoint::qualifying(b)
{
    let z=sentinel();
    assert(z[0]==0 && z[1]==0 && z[2]==0 && z[3]==0);
    assert(((0u32<<24)|(0u32<<16)|(0u32<<8)|0u32)==0u32) by(bit_vector);
    assert(wire::word_at(z,0)==0);
    if weights.len()>=155582464 && wire::genuine(weights,request,b,stop) {
        checkpoint::genuine_qualifies(weights,request,b,stop);
    }
}

// The acquire load's value is the only selector. On a hit, release/acquire on
// the enrolled single writer binds the 16 relaxed byte loads to its record.
// On a miss the byte loads can be mixed, including concurrent partial stores.
pub fn mask_record(eligible:bool,loads:&[u8;16])->(out:[u8;16])
    ensures out@==if eligible {loads@}else{sentinel()}
{
    let mask=0u8.wrapping_sub(eligible as u8);
    let mut out=[0u8;16];let mut i=0usize;
    while i<16
        invariant i<=16,mask==0u8.wrapping_sub(eligible as u8),forall|k:int|0<=k<i ==> #[trigger] out@[k]==if eligible {loads@[k]}else{0u8}
        decreases 16-i
    {
        let b=loads[i];out[i]=mask & b;
        assert((mask & b)==if eligible {b}else{0u8}) by(bit_vector)
            requires mask==0u8.wrapping_sub(eligible as u8);
        i+=1;
    }
    if eligible {assert(out@ =~= loads@);} else {assert(out@ =~= sentinel());}
    out
}

// The miss sentinel and every timely record enter the same normal 16-byte
// completion path. A timely tagged count-zero model record still qualifies.
pub fn seal_selected<P:Primitives>(server:&mut Channel<P>,gate:&mut Gate,request:&[u8],
    eligible:bool,loads:&[u8;16],plain:&mut[u8;30],frame:&mut[u8;50],
    Ghost(s):Ghost<State>,Ghost(at):Ghost<nat>,Ghost(weights):Ghost<Seq<f32>>,Ghost(stop):Ghost<bool>) -> (ok:bool)
    requires old(gate).valid(),old(gate).running(),request.len()>=9,
        valid(s),applies(s.control,Row{at,event:Event::Select}),
        eligible==s.slot.ready,eligible ==> s.slot.body==Some(loads@),
    ensures final(gate).terminal(),op::zero(final(plain)@),
        final(server).seal_calls()==old(server).seal_calls()+1,
        !old(server).failed() && !old(server).send_used() ==> ok,
        !ok ==> op::zero(final(frame)@),
        ok ==> ({
            let p=final(server).sent().last();let body=p.subrange(14,30);
            let pick=step(s,Step::Public(Row{at,event:Event::Select})).picked;
            &&& pick==Some(if eligible {Some(body)}else{None})
            &&& p==response::plain(request@,body) && p.len()==30 && body.len()==16
            &&& eligible ==> body==loads@
            &&& !eligible ==> body==sentinel() && !checkpoint::qualifying(body)
                && !wire::genuine(weights,request@.skip(9),body,stop)
            &&& wire::genuine(weights,request@.skip(9),loads@,true) ==>
                checkpoint::qualifying(body)==eligible && !wire::decodable_reply(body)
            &&& weights.len()>=155582464 && wire::genuine(weights,request@.skip(9),loads@,stop)
                ==> checkpoint::qualifying(body)==eligible
            &&& final(frame)@==date_boundary::packet_game::packet_frame(
                P::seal_model(old(server).send_key(),0,Seq::empty(),p))
            &&& final(frame)@.skip(4).len()==46
        }),
{
    let mut body=mask_record(eligible,loads);
    proof {disjoint(weights,request@.skip(9),loads@,stop);}
    let mut msg=[0u8;26];msg[10..].copy_from_slice(&body);
    assert(msg@.subrange(10,26) =~= body@);
    let n=composition::encode_response(gate,&mut msg,request,Completion::Complete(16));
    let mut id=[0u8;8];id.copy_from_slice(&request[1..9]);
    let ghost m=msg@.subrange(0,n as int);
    assert(composition::selected(Completion::Complete(16),body@,m[9],m.subrange(10,m.len() as int)));
    assert(body@.subrange(0,16) =~= body@);
    assert(m.subrange(10,m.len() as int).len()==16);
    assert(n==26);assert(m =~= msg@);assert(m.subrange(10,26) =~= body@);
    assert(op::send_ready(op::Kind::Response(id),16,m,30,50));
    let ok=op::send(server,&op::Kind::Response(id),16,&msg[..n],plain,frame);
    proof {
        if ok {
            let p=server.sent().last();
            assert(p.subrange(4,30) =~= m);
            assert(p.subrange(14,30) =~= body@);
            assert(p =~= response::plain(request@,body@)) by {
                assert forall|i:int|0<=i<30 implies p[i]==#[trigger] response::plain(request@,body@)[i] by {
                    if i>=4 {assert(p.subrange(4,30)[i-4]==p[i]);}
                    if 5<=i<13 {assert(m[i-4]==id@[i-5]);}
                }
            }
        }
    }
    composition::clear(&mut msg);composition::clear(&mut body);
    ok
}

pub enum Sent { NoSeal, WriteError, Complete }

// Record the actual I/O outcome separately from the scheduled selection.
// In particular, the syscall can fail after exposing a prefix of the frame.
pub fn publish<P:Primitives,I:Io>(server:&mut Channel<P>,gate:&mut Gate,io:&mut I,request:&[u8],
    eligible:bool,loads:&[u8;16],plain:&mut[u8;30],frame:&mut[u8;50],
    Ghost(s):Ghost<State>,Ghost(at):Ghost<nat>,Ghost(weights):Ghost<Seq<f32>>,Ghost(stop):Ghost<bool>)
    ->(out:Sent)
    requires old(gate).valid(),old(gate).running(),request.len()>=9,
        valid(s),applies(s.control,Row{at,event:Event::Select}),
        eligible==s.slot.ready,eligible ==> s.slot.body==Some(loads@),
    ensures final(server).seal_calls()==old(server).seal_calls()+1,
        final(io).received()==old(io).received(),
        out is NoSeal ==> final(io).observed()==old(io).observed(),
        !old(server).failed() && !old(server).send_used() ==> !(out is NoSeal),
        !(out is NoSeal) ==> ({
            let body=if eligible {loads@}else{sentinel()};
            let packet=effects::frame(P::seal_model(old(server).send_key(),0,Seq::empty(),response::plain(request@,body)));
            &&& packet==final(frame)@ && packet.len()==50
            &&& effects::extension(old(io).observed(),final(io).observed(),packet)
            &&& out is Complete ==> final(io).observed()==old(io).observed()+packet
            &&& I::complete_by_count() ==> ((out is Complete)==(final(io).observed().len()==old(io).observed().len()+50))
        }),
{
    let ok=seal_selected(server,gate,request,eligible,loads,plain,frame,Ghost(s),Ghost(at),Ghost(weights),Ghost(stop));
    if !ok {return Sent::NoSeal;}
    let ghost cipher=frame@.skip(4);
    assert(effects::frame(cipher) =~= frame@);
    if effects::write_frame(io,&frame[4..],46).is_ok() {Sent::Complete} else {Sent::WriteError}
}
}
