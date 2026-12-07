//! One public instruction quantum shared by a finite, closed set of runnable
//! computations. A run may be split anywhere and tasks may migrate or interleave.
//! Deployment must enforce a precise global stop across the included CPUs, count
//! the same user-mode instructions as the capture, and supply public, validated
//! remaining capacities. An ordinary wall-clock timer, independently programmed
//! per-CPU counters or a blocking task do not establish these premises.
use crate::{generate_instruction_count as gen, instruction_count_game as game, retired_epoch as epoch};
use vstd::prelude::*;

#[path = "isa_quota_cut.rs"]
pub mod isa;

verus! {

pub struct Roster {
    pub tasks:Seq<epoch::Task>,
    pub slot:spec_fn(epoch::Task)->int,
}

pub open spec fn canonical(roster:Roster,cap:Seq<nat>)->bool {
    &&& roster.tasks.len()==cap.len()
    &&& forall|i:int| 0<=i<cap.len() ==> (roster.slot)(#[trigger] roster.tasks[i])==i
}

pub open spec fn available(cap:Seq<nat>)->nat decreases cap.len() {
    if cap.len()==0 {0} else {available(cap.drop_last())+cap.last()}
}

pub open spec fn exhausted(cap:Seq<nat>)->bool decreases cap.len() {
    cap.len()==0 || (cap.last()==0 && exhausted(cap.drop_last()))
}

pub open spec fn allowance(budget:nat,work:nat)->nat {
    if budget<work {budget} else {work}
}

proof fn drained(cap:Seq<nat>)
    requires exhausted(cap),
    ensures available(cap)==0,
    decreases cap.len(),
{
    if cap.len()>0 {drained(cap.drop_last());}
}

proof fn debit(cap:Seq<nat>,i:int,n:nat)
    requires 0<=i<cap.len(), n<=cap[i],
    ensures available(cap.update(i,(cap[i]-n) as nat))+n==available(cap),
    decreases cap.len(),
{
    let next=cap.update(i,(cap[i]-n) as nat);
    if i+1==cap.len() {
        assert(next.drop_last() =~= cap.drop_last());
    } else {
        assert(next.drop_last() =~= cap.drop_last().update(i,(cap[i]-n) as nat));
        debit(cap.drop_last(),i,n);
    }
}

// This is a local replay rule. Ignore a kernel/external run. Debit an
// included run to its own lifetime-qualified task and the outstanding public
// quantum. At a genuine scheduler stop, any unspent quantum requires all
// tasks to have finished. No equality of totals across tasks or runs is input.
pub open spec fn checked(reg:epoch::Registry,roster:Roster,cap:Seq<nat>,budget:nat,r:Seq<epoch::Run>)
    ->bool decreases r.len() {
    if r.len()==0 {budget==0 || exhausted(cap)}
    else {
        let x=r.first();
        if !epoch::included(reg,x) {checked(reg,roster,cap,budget,r.skip(1))}
        else {
            let i=(roster.slot)(x.task);
            &&& 0<=i<cap.len() && i<roster.tasks.len() && roster.tasks[i]==x.task
            &&& x.n<=cap[i] && x.n<=budget
            &&& checked(reg,roster,cap.update(i,(cap[i]-x.n) as nat),(budget-x.n) as nat,r.skip(1))
        }
    }
}

// Local capacity at the next cut. Two schedules may leave different
// vectors even when the next public scalar amount is the same.
pub open spec fn remaining(reg:epoch::Registry,roster:Roster,cap:Seq<nat>,r:Seq<epoch::Run>)
    ->Seq<nat> decreases r.len() {
    if r.len()==0 {cap} else {
        let x=r.first();
        let i=(roster.slot)(x.task);
        let next=if epoch::included(reg,x) {cap.update(i,(cap[i]-x.n) as nat)} else {cap};
        remaining(reg,roster,next,r.skip(1))
    }
}

pub proof fn quantum(reg:epoch::Registry,roster:Roster,cap:Seq<nat>,budget:nat,r:Seq<epoch::Run>)
    requires canonical(roster,cap),checked(reg,roster,cap,budget,r),
    ensures epoch::amount(reg,r,None)==allowance(budget,available(cap)),
        available(remaining(reg,roster,cap,r))+epoch::amount(reg,r,None)==available(cap),
        canonical(roster,remaining(reg,roster,cap,r)),
    decreases r.len(),
{
    if r.len()==0 {
        if budget>0 {drained(cap);}
        assert(epoch::amount(reg,r,None)==0);
        assert(allowance(budget,available(cap))==0);
    } else {
        let x=r.first();
        let tail=r.skip(1);
        let head=seq![x];
        assert(r =~= head+tail);
        epoch::joined(reg,head,tail,None);
        assert(head.drop_last().len()==0);
        assert(head.last()==x);
        reveal_with_fuel(epoch::amount,2);
        assert(epoch::amount(reg,head,None)==if epoch::included(reg,x) {x.n} else {0});
        assert(epoch::amount(reg,r,None)==epoch::amount(reg,head,None)+epoch::amount(reg,tail,None));
        if epoch::included(reg,x) {
            let i=(roster.slot)(x.task);
            let next=cap.update(i,(cap[i]-x.n) as nat);
            debit(cap,i,x.n);
            quantum(reg,roster,next,(budget-x.n) as nat,tail);
            assert(allowance(budget,available(cap))==x.n+allowance((budget-x.n) as nat,available(next)));
        } else {
            quantum(reg,roster,cap,budget,tail);
        }
    }
}

pub proof fn interleavings(reg1:epoch::Registry,reg2:epoch::Registry,a:Roster,b:Roster,
    caps1:Seq<nat>,caps2:Seq<nat>,budget:nat,left:Seq<epoch::Run>,right:Seq<epoch::Run>)
    requires canonical(a,caps1),canonical(b,caps2),available(caps1)==available(caps2),
        checked(reg1,a,caps1,budget,left),checked(reg2,b,caps2,budget,right),
    ensures epoch::amount(reg1,left,None)==epoch::amount(reg2,right,None),
        available(remaining(reg1,a,caps1,left))==available(remaining(reg2,b,caps2,right)),
{
    quantum(reg1,a,caps1,budget,left);
    quantum(reg2,b,caps2,budget,right);
}

// A closed ordinary Decoder::step at public round r has this remaining
// capacity from any validated interior offset. The native checker binds the
// history-dependent span and enclosing CALL position to the enrolled ELF.
pub proof fn decoder_capacity(r:nat,already:nat)
    requires r<gen::ROUNDS,already<=gen::step_span(r),
    ensures ({
        let at=gen::Cursor::Round(r,gen::Phase::StepCall,gen::STEP_CALL as nat);
        let w=gen::Window{begin:at,end:at};
        let s=gen::StepOffsets{begin:already,end:gen::step_span(r)};
        &&& gen::step_window(w,s)
        &&& gen::count(w)==0 && gen::resets(w,s)==0
        &&& gen::decoder_steps(w,s)==gen::step_span(r)-already
    }),
{
    gen::inside_step(r,already,gen::step_span(r));
    gen::split_children(
        gen::Window{begin:gen::Cursor::Round(r,gen::Phase::StepCall,gen::STEP_CALL as nat),
                    end:gen::Cursor::Round(r,gen::Phase::StepCall,gen::STEP_CALL as nat)},
        gen::StepOffsets{begin:already,end:gen::step_span(r)});
}

pub open spec fn decoder_roster(task:epoch::Task)->Roster {
    Roster{tasks:seq![task],slot:|_:epoch::Task|0int}
}

pub open spec fn decoder_remaining(r:nat,already:nat)->nat {
    let at=gen::Cursor::Round(r,gen::Phase::StepCall,gen::STEP_CALL as nat);
    gen::decoder_steps(gen::Window{begin:at,end:at},
        gen::StepOffsets{begin:already,end:gen::step_span(r)})
}

pub proof fn decoder_quantum(reg:epoch::Registry,task:epoch::Task,r:nat,already:nat,budget:nat,
    chunks:Seq<epoch::Run>)
    requires reg(task) is Service,r<gen::ROUNDS,already<=gen::step_span(r),
        checked(reg,decoder_roster(task),seq![decoder_remaining(r,already)],budget,chunks),
    ensures epoch::amount(reg,chunks,None)==allowance(budget,(gen::step_span(r)-already) as nat),
{
    decoder_capacity(r,already);
    let cap=seq![decoder_remaining(r,already)];
    assert(canonical(decoder_roster(task),cap));
    quantum(reg,decoder_roster(task),cap,budget,chunks);
    reveal_with_fuel(available,2);
}

// The plan charges the public allowance; native windows and scheduler replay
// are checked for this particular capture. Other captures may choose another
// task order and consume different amounts per component.
pub proof fn common<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:epoch::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,c:(bool,T),roster:Roster,cap:Seq<nat>,budget:nat)
    requires canonical(roster,cap), ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let v=src(s,u,a,c,p);
        &&& epoch::matches_windows(z.profile,reg,v)
        &&& checked(reg,roster,cap,budget,v.runs)
        &&& game::public_cost(z.profile,p)==allowance(budget,available(cap))
    }),
    ensures epoch::common(z,reg,src,s,u,a,c),
{
    let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
    quantum(reg,roster,cap,budget,src(s,u,a,c,p).runs);
}
}
