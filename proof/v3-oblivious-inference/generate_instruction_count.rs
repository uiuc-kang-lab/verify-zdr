//! Caller-only instruction progress in the pinned x86 service generate function.
//! Normal enrolled execution has a nonempty cache and a 151936-word vocabulary.
//! Entry, decoder-step and cleanup calls retire here. Their callee bodies do not.
use vstd::prelude::*;

verus! {

pub const ROUNDS:u64=262;
pub const PROMPT_ROUNDS:u64=261;
pub const SCAN_VISITS:u64=151935;
pub const ENTRY:u64=42;
pub const SELECT:u64=4;
pub const PROMPT_LOADS:u64=2;
pub const STEP_CALL:u64=26;
pub const STEP_CALLER:u64=4588018;
pub const STEP_COMPUTE:u64=7571493898;
pub const STEP_ALIGNED_BASE:u64=7571952692;
pub const STEP_UNALIGNED_BASE:u64=7571956284;
pub const STEP_HISTORY:u64=863296;
pub const SCAN_SETUP:u64=29;
pub const LOGIT:u64=39;
pub const BACK:u64=1;
pub const UPDATE:u64=27;
pub const EXIT:u64=71;
pub const ENTRY_CACHE:u64=20;
pub const ENTRY_SCRATCH:u64=29;
pub const EXIT_CACHE:u64=10;
pub const EXIT_SCRATCH:u64=20;
pub const EXIT_LOGITS:u64=25;
pub const RESET_ALIGNED:u64=14;
pub const RESET_UNALIGNED:u64=22;
pub const COMPLETE:u64=1552495259;

pub enum Phase { Select, PromptLoads, StepCall, ScanSetup, Logit(nat), Back, Update }
pub enum Cursor { Entry(nat), Round(nat,Phase,nat), Exit(nat) }
pub struct Window {pub begin:Cursor,pub end:Cursor}

pub open spec fn prompt(r:nat)->nat {if r<PROMPT_ROUNDS {PROMPT_LOADS as nat} else {0}}
pub open spec fn span(r:nat)->nat {
    SELECT as nat+prompt(r)+STEP_CALL as nat+SCAN_SETUP as nat+
        SCAN_VISITS as nat*LOGIT as nat+BACK as nat+UPDATE as nat
}
pub open spec fn first(r:nat)->nat {
    let prompts=if r<PROMPT_ROUNDS {r} else {PROMPT_ROUNDS as nat};
    ENTRY as nat+r*span(ROUNDS as nat)+prompts*PROMPT_LOADS as nat
}
pub open spec fn offset(r:nat,p:Phase)->nat {
    let call=SELECT as nat+prompt(r);
    let setup=call+STEP_CALL as nat;
    let scan=setup+SCAN_SETUP as nat;
    let back=scan+SCAN_VISITS as nat*LOGIT as nat;
    match p {
        Phase::Select=>0,Phase::PromptLoads=>SELECT as nat,Phase::StepCall=>call,
        Phase::ScanSetup=>setup,Phase::Logit(i)=>scan+(i-1) as nat*LOGIT as nat,
        Phase::Back=>back,Phase::Update=>back+BACK as nat,
    }
}
pub open spec fn valid(c:Cursor)->bool {
    match c {
        Cursor::Entry(n)=>n<=ENTRY,Cursor::Exit(n)=>n<=EXIT,
        Cursor::Round(r,p,n)=>r<ROUNDS && match p {
            Phase::Select=>n<=SELECT,Phase::PromptLoads=>r<PROMPT_ROUNDS && n<=PROMPT_LOADS,
            Phase::StepCall=>n<=STEP_CALL,Phase::ScanSetup=>n<=SCAN_SETUP,
            Phase::Logit(i)=>1<=i<=SCAN_VISITS && n<=LOGIT,Phase::Back=>n<=BACK,Phase::Update=>n<=UPDATE,
        },
    }
}
pub open spec fn progress(c:Cursor)->nat {
    match c {
        Cursor::Entry(n)=>n,Cursor::Round(r,p,n)=>first(r)+offset(r,p)+n,
        Cursor::Exit(n)=>first(ROUNDS as nat)+n,
    }
}
pub open spec fn valid_window(w:Window)->bool {valid(w.begin) && valid(w.end) && progress(w.begin)<=progress(w.end)}
pub open spec fn count(w:Window)->nat {(progress(w.end)-progress(w.begin)) as nat}
pub open spec fn whole()->Window {Window{begin:Cursor::Entry(0),end:Cursor::Exit(EXIT as nat)}}

// An observation inside step leaves the generation caller immediately
// after its call instruction. Only here can the step caller be part-way
// through the current round. The enrolled producer's scratch starts at
// 8 modulo 16. Each preceding position contributes one more history token.
pub struct StepOffsets {pub begin:nat,pub end:nat}
pub open spec fn step_span(r:nat)->nat {STEP_UNALIGNED_BASE as nat+(r+1)*STEP_HISTORY as nat}
pub open spec fn prefix(r:nat)->nat {
    r*STEP_UNALIGNED_BASE as nat+(STEP_HISTORY as nat/2)*r*(r+1)
}
pub proof fn next_step(r:nat)
    ensures prefix(0)==0, prefix(r+1)==prefix(r)+step_span(r),
{ assert(prefix(0)==0) by(compute_only);
  assert(prefix(r+1)==prefix(r)+step_span(r)) by(nonlinear_arith)
    requires STEP_HISTORY==863296,STEP_UNALIGNED_BASE==7571956284; }
// The parent CALL has retired when n reaches its cut. At that coordinate
// the child offset runs from zero to RET. The next caller instruction
// starts with that complete child count already in the prefix.
pub open spec fn reset_at(n:nat,cut:u64,cost:u64,inside:nat)->nat {
    if n<cut {0} else if n==cut {inside} else {cost as nat}
}
pub open spec fn reset_limit(c:Cursor)->nat {
    match c {
        Cursor::Entry(n)=>if n==ENTRY_CACHE {RESET_ALIGNED as nat}
            else if n==ENTRY_SCRATCH {RESET_UNALIGNED as nat} else {0},
        Cursor::Exit(n)=>if n==EXIT_CACHE || n==EXIT_LOGITS {RESET_ALIGNED as nat}
            else if n==EXIT_SCRATCH {RESET_UNALIGNED as nat} else {0},
        _=>0,
    }
}
pub open spec fn reset_progress(c:Cursor,inside:nat)->nat {
    let entry=RESET_ALIGNED as nat+RESET_UNALIGNED as nat;
    match c {
        Cursor::Entry(n)=>reset_at(n,ENTRY_CACHE,RESET_ALIGNED,inside)
            +reset_at(n,ENTRY_SCRATCH,RESET_UNALIGNED,inside),
        Cursor::Exit(n)=>entry+reset_at(n,EXIT_CACHE,RESET_ALIGNED,inside)
            +reset_at(n,EXIT_SCRATCH,RESET_UNALIGNED,inside)+reset_at(n,EXIT_LOGITS,RESET_ALIGNED,inside),
        _=>entry,
    }
}
pub open spec fn decoder_progress(c:Cursor,inside:nat)->nat {
    match c {
        Cursor::Entry(_)=>0,
        Cursor::Exit(_)=>prefix(ROUNDS as nat),
        Cursor::Round(r,p,n)=>prefix(r)+match p {
            Phase::Select|Phase::PromptLoads=>0nat,
            Phase::StepCall=>if n==STEP_CALL {inside} else {0nat},
            _=>step_span(r),
        }
    }
}
pub open spec fn step_progress(c:Cursor,inside:nat)->nat {
    decoder_progress(c,inside)+reset_progress(c,inside)
}
pub open spec fn admissible(c:Cursor,n:nat)->bool {
    match c {
        Cursor::Round(r,Phase::StepCall,k) if k==STEP_CALL => n<=step_span(r),
        _=>n<=reset_limit(c),
    }
}
pub open spec fn step_window(w:Window,s:StepOffsets)->bool {
    valid_window(w) && admissible(w.begin,s.begin) && admissible(w.end,s.end)
        && decoder_progress(w.begin,s.begin)<=decoder_progress(w.end,s.end)
        && reset_progress(w.begin,s.begin)<=reset_progress(w.end,s.end)
}
pub open spec fn steps(w:Window,s:StepOffsets)->nat {
    (step_progress(w.end,s.end)-step_progress(w.begin,s.begin)) as nat
}
pub open spec fn resets(w:Window,s:StepOffsets)->nat {
    (reset_progress(w.end,s.end)-reset_progress(w.begin,s.begin)) as nat
}
pub open spec fn decoder_steps(w:Window,s:StepOffsets)->nat {
    (decoder_progress(w.end,s.end)-decoder_progress(w.begin,s.begin)) as nat
}
pub proof fn split_children(w:Window,s:StepOffsets)
    requires step_window(w,s),
    ensures steps(w,s)==resets(w,s)+decoder_steps(w,s),
{}
pub proof fn inside_step(r:nat,a:nat,b:nat)
    requires r<ROUNDS, a<=b<=step_span(r),
    ensures ({
        let at=Cursor::Round(r,Phase::StepCall,STEP_CALL as nat);
        let w=Window{begin:at,end:at};
        let s=StepOffsets{begin:a,end:b};
        &&& step_window(w,s) && count(w)==0 && steps(w,s)==b-a
        &&& step_progress(at,step_span(r))==step_progress(Cursor::Round(r,Phase::ScanSetup,0),0)
    }),
{}
pub proof fn inside_reset(c:Cursor,a:nat,b:nat)
    requires valid(c),reset_limit(c)>0,a<=b<=reset_limit(c),
    ensures ({
        let w=Window{begin:c,end:c};
        let s=StepOffsets{begin:a,end:b};
        &&& step_window(w,s) && count(w)==0 && steps(w,s)==b-a
        &&& resets(w,s)==b-a && decoder_steps(w,s)==0
    }),
{
    match c {Cursor::Entry(_)=>{},Cursor::Exit(_)=>{},_=>{}}
}

pub proof fn nested_counts(w:Window,s:StepOffsets,m:Cursor,n:nat)
    requires step_window(w,s), valid(m), admissible(m,n), progress(w.begin)<=progress(m)<=progress(w.end),
        step_progress(w.begin,s.begin)<=step_progress(m,n)<=step_progress(w.end,s.end),
    ensures ({
        let full=whole();
        let all=StepOffsets{begin:0,end:0};
        let a=Window{begin:w.begin,end:m};let b=Window{begin:m,end:w.end};
        &&& count(full)+steps(full,all)==2_015_148_178_841
        &&& count(w)+steps(w,s)==count(a)+steps(a,StepOffsets{begin:s.begin,end:n})
            +count(b)+steps(b,StepOffsets{begin:n,end:s.end})
    }),
{ completed(w,m);
  assert(prefix(262)==2_013_595_683_496) by(compute_only);
  assert(prefix(0)==0) by(compute_only);
}

pub proof fn boundaries(r:nat,i:nat)
    requires r<ROUNDS,1<=i<=SCAN_VISITS,
    ensures ({
        let cursor=|p:Phase,n:nat|progress(Cursor::Round(r,p,n));
        &&& progress(Cursor::Entry(ENTRY as nat))==progress(Cursor::Round(0,Phase::Select,0))
        &&& cursor(Phase::Select,SELECT as nat)==(if r<PROMPT_ROUNDS {cursor(Phase::PromptLoads,0)}
            else {cursor(Phase::StepCall,0)})
        &&& r<PROMPT_ROUNDS ==> cursor(Phase::PromptLoads,PROMPT_LOADS as nat)==cursor(Phase::StepCall,0)
        &&& cursor(Phase::StepCall,STEP_CALL as nat)==cursor(Phase::ScanSetup,0)
        &&& cursor(Phase::ScanSetup,SCAN_SETUP as nat)==cursor(Phase::Logit(1),0)
        &&& cursor(Phase::Logit(i),LOGIT as nat)==(if i<SCAN_VISITS {cursor(Phase::Logit(i+1),0)}
            else {cursor(Phase::Back,0)})
        &&& cursor(Phase::Back,BACK as nat)==cursor(Phase::Update,0)
        &&& cursor(Phase::Update,UPDATE as nat)==(if r+1<ROUNDS {progress(Cursor::Round(r+1,Phase::Select,0))}
            else {progress(Cursor::Exit(0))})
    })
{
    assert(span(ROUNDS as nat)==5925552) by(compute_only);
    assert(PROMPT_LOADS==2);
    assert(first(r+1)==first(r)+span(r)) by {
        if r<PROMPT_ROUNDS {} else {}
    }
    assert(offset(r,Phase::Logit(i))+LOGIT as nat==
        (if i<SCAN_VISITS {offset(r,Phase::Logit(i+1))} else {offset(r,Phase::Back)}));
    assert(offset(r,Phase::Update)+UPDATE as nat==span(r));
    assert(progress(Cursor::Exit(0))==first(ROUNDS as nat));
}

pub proof fn completed(w:Window,middle:Cursor)
    requires valid_window(w),valid(middle),progress(w.begin)<=progress(middle)<=progress(w.end),
    ensures valid_window(whole()),count(whole())==COMPLETE,
        progress(w.end)<=COMPLETE,
        count(w)==count(Window{begin:w.begin,end:middle})+count(Window{begin:middle,end:w.end}),
{
    if let Cursor::Round(r,p,n)=w.end {
        match p {
            Phase::Select=>{},Phase::PromptLoads=>{},Phase::StepCall=>{},Phase::ScanSetup=>{},
            Phase::Logit(i)=>{assert(i<=SCAN_VISITS);},Phase::Back=>{},Phase::Update=>{},
        }
        assert(offset(r,p)+n<=span(r));
        assert(span(ROUNDS as nat)==5925552) by(compute_only);
        boundaries(r,1);
        assert(first(r)+span(r)<=first(ROUNDS as nat));
    }
}

// Native execution evidence supplies the consecutive cuts for one invocation.
// Opportunities before entry or after return can use zero-width windows.
pub open spec fn terminal(start:Cursor,windows:Seq<Window>)->Cursor {
    if windows.len()==0 {start} else {windows.last().end}
}
pub open spec fn continuous(start:Cursor,windows:Seq<Window>)->bool decreases windows.len() {
    if windows.len()==0 {valid(start)} else {
        let p=windows.drop_last();
        continuous(start,p) && valid_window(windows.last()) &&
            progress(terminal(start,p))==progress(windows.last().begin)
    }
}
pub open spec fn sum(windows:Seq<Window>)->nat decreases windows.len() {
    if windows.len()==0 {0} else {sum(windows.drop_last())+count(windows.last())}
}
pub proof fn ledger(start:Cursor,windows:Seq<Window>)
    requires continuous(start,windows),
    ensures progress(start)+sum(windows)==progress(terminal(start,windows)),
        start==whole().begin && terminal(start,windows)==whole().end ==> sum(windows)==COMPLETE,
    decreases windows.len(),
{
    if windows.len()>0 {ledger(start,windows.drop_last());}
}

}
