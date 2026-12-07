//! Supervised service worker, from entry to ret, including the two wire
//! codecs, request copy, FP initialization, two ID wipes, and ordinary deadline
//! check through the musl dispatcher. Other called bodies have independent coordinates.
#[path="guest_vdso_count.rs"]
pub mod vdso;
use crate::generate_instruction_count as gen;
use vstd::prelude::*;
verus! {
pub enum Channel { Array, List, Zero }
pub enum Outcome { Disconnected, FpFailure, ResponseOk, ErrorTag0, ErrorTag1, ErrorTag23 }
// OnceLock state and result storage, observed separately from the result bit.
pub enum Cancellation { UnavailableTag0, UnavailableTag1, UnavailableTag23,
    CachedBool, CachedTag0, CachedTag1, CachedTag23,
    InitializeBool, InitializeTag0, InitializeTag1, InitializeTag23 }
pub open spec fn cancellation(c:Cancellation)->nat {
    match c {
        Cancellation::UnavailableTag0=>22, Cancellation::UnavailableTag1=>27, Cancellation::UnavailableTag23=>20,
        Cancellation::CachedBool=>15, Cancellation::CachedTag0=>24, Cancellation::CachedTag1=>29,
        Cancellation::CachedTag23=>22, Cancellation::InitializeBool=>21, Cancellation::InitializeTag0=>30,
        Cancellation::InitializeTag1=>35, Cancellation::InitializeTag23=>28,
    }
}
// Successful CLOCK_MONOTONIC dispatch. The earlier clock call in arm() has
// resolved the loader slot. The vDSO and kernel bodies remain separate.
pub enum Clock { CachedVdso, CachedMissingSyscall, CachedVdsoSyscall }
pub open spec fn clock(c:Clock)->nat {
    match c {
        Clock::CachedVdso=>15, Clock::CachedMissingSyscall=>24, Clock::CachedVdsoSyscall=>29,
    }
}
// Complete receive on the first successful capacity-one slot CAS with an empty
// waker. Other queue schedules are charged to the remaining thread work.
pub const READY_ARRAY_RECEIVE:u64=156;
pub struct Control {pub vdso:Option<vdso::Trace>,pub ready_array:bool, pub clock:Clock, pub cancel:Cancellation,pub channel:Channel, pub result:Outcome, pub last_array_ref:bool, pub drop_array:bool }
pub struct Window { pub control:Control, pub begin:nat, pub end:nat }

// Each row gives the projected instruction total for an ordinary release,
// a last reference and a last reference that destroys the array channel.
// All three columns coincide for the list and rendezvous channels.
pub open spec fn totals(channel:Channel,result:Outcome)->(nat,nat,nat) {
    match (channel,result) {
        (Channel::Array,Outcome::Disconnected)=>(34,40,42),
        (Channel::Array,Outcome::FpFailure)=>(1936,1942,1944),
        (Channel::Array,Outcome::ResponseOk)=>(10625,10631,10633),
        (Channel::Array,Outcome::ErrorTag0)=>(10584,10590,10592),
        (Channel::Array,Outcome::ErrorTag1)=>(10591,10597,10599),
        (Channel::Array,Outcome::ErrorTag23)=>(10582,10588,10590),
        (Channel::List,Outcome::Disconnected)=>(38,38,38),
        (Channel::List,Outcome::FpFailure)=>(1940,1940,1940),
        (Channel::List,Outcome::ResponseOk)=>(10627,10627,10627),
        (Channel::List,Outcome::ErrorTag0)=>(10586,10586,10586),
        (Channel::List,Outcome::ErrorTag1)=>(10593,10593,10593),
        (Channel::List,Outcome::ErrorTag23)=>(10584,10584,10584),
        (Channel::Zero,Outcome::Disconnected)=>(35,35,35),
        (Channel::Zero,Outcome::FpFailure)=>(1938,1938,1938),
        (Channel::Zero,Outcome::ResponseOk)=>(10625,10625,10625),
        (Channel::Zero,Outcome::ErrorTag0)=>(10584,10584,10584),
        (Channel::Zero,Outcome::ErrorTag1)=>(10591,10591,10591),
        (Channel::Zero,Outcome::ErrorTag23)=>(10582,10582,10582),
    }
}
pub open spec fn receive(c:Control)->nat {
    if c.ready_array && c.channel is Array && !(c.result is Disconnected) {READY_ARRAY_RECEIVE as nat} else {0}
}
// None leaves the external provider to the residual. A supplied route is
// matched to the warm musl result at this cut. Clock data and retry decisions
// require placement evidence; equal histories alone do not select a route.
pub open spec fn clock_supported(c:Control)->bool {
    match c.vdso {
        None=>true,
        Some(t)=> c.result is ResponseOk && match c.clock {
            Clock::CachedVdso=>vdso::success(t),
            Clock::CachedVdsoSyscall=>vdso::result(t) is OtherError,
            Clock::CachedMissingSyscall=>false,
        }
    }
}
pub open spec fn provider(c:Control)->nat {
    if c.vdso.is_some() && clock_supported(c) {vdso::count(c.vdso.unwrap())} else {0}
}
pub open spec fn total(c:Control)->nat {
    let values=totals(c.channel,c.result);
    let core=if !c.last_array_ref {values.0} else if c.drop_array {values.2} else {values.1};
    let sample=match c.result {Outcome::ResponseOk=>clock(c.clock), _=>0nat};
    provider(c)+receive(c)+core+sample+match c.result {Outcome::Disconnected|Outcome::FpFailure=>0nat,_=>cancellation(c.cancel)}
}
pub open spec fn offset(c:Control,pos:nat)->nat {if pos<total(c) {pos} else {total(c)}}
pub open spec fn count(w:Window)->nat {(offset(w.control,w.end)-offset(w.control,w.begin)) as nat}
// The CALL itself retires in the parent. These prefixes include every
// projected worker instruction through that CALL; receive() counts a verified
// fast receive separately. The generator's first instruction is still pending.
pub const BEFORE_GENERATE_ARRAY:u64=8545;
pub const BEFORE_GENERATE_LIST:u64=8547;
pub const BEFORE_GENERATE_ZERO:u64=8547;
pub open spec fn calls_generate(c:Control)->bool {
    !(c.result is Disconnected || c.result is FpFailure)
}
pub open spec fn call_position(c:Control)->nat {
    receive(c)+match c.channel {Channel::Array=>BEFORE_GENERATE_ARRAY as nat,
        Channel::List=>BEFORE_GENERATE_LIST as nat,Channel::Zero=>BEFORE_GENERATE_ZERO as nat}
}
pub open spec fn child_position(g:gen::Cursor,inner:nat)->nat {
    gen::progress(g)+gen::step_progress(g,inner)
}
pub open spec fn child_full()->nat {child_position(gen::whole().end,0)}
pub proof fn child_extents()
    ensures child_position(gen::whole().begin,0)==0,child_full()==2_015_148_178_841,
{
    assert(child_position(gen::whole().begin,0)==0) by(compute_only);
    assert(child_full()==2_015_148_178_841) by(compute_only);
}

// A cut of one identified dynamic worker/generate pair. When no call was
// reached, there is no child progress. At the CALL the parent's coordinate
// stays fixed across all 262 rounds and the five resets, including their RETs.
pub open spec fn ordered_cut(c:Control,w:nat,g:gen::Cursor,inner:nat)->bool {
    let parent=offset(c,w);
    let child=child_position(g,inner);
    &&& gen::valid(g) && gen::admissible(g,inner)
    &&& if !calls_generate(c) {child==0} else {
        &&& child<=child_full()
        &&& parent<call_position(c) ==> child==0
        &&& parent>call_position(c) ==> child==child_full()
    }
}
pub open spec fn ordered(w:Window,g:gen::Window,s:gen::StepOffsets)->bool {
    &&& w.begin<=w.end && gen::step_window(g,s)
    &&& ordered_cut(w.control,w.begin,g.begin,s.begin)
    &&& ordered_cut(w.control,w.end,g.end,s.end)
}
pub proof fn phases(c:Control,w:nat,g:gen::Cursor,inner:nat)
    requires ordered_cut(c,w,g,inner),
    ensures ({
        let child=child_position(g,inner);
        let call=call_position(c);
        let parent=offset(c,w);
        &&& 0<child<child_full() ==> calls_generate(c) && parent==call
        &&& child>0 ==> calls_generate(c) && parent>=call
        &&& calls_generate(c) && child<child_full() ==> parent<=call
        &&& !calls_generate(c) ==> child==0
    }),
{}

pub proof fn projected_window(w:Window,g:gen::Window,s:gen::StepOffsets)
    requires ordered(w,g,s),
    ensures ({
        let a=offset(w.control,w.begin)+child_position(g.begin,s.begin);
        let b=offset(w.control,w.end)+child_position(g.end,s.end);
        &&& b>=a
        &&& b-a==count(w)+gen::count(g)+gen::steps(g,s)
        &&& offset(w.control,w.begin)>call_position(w.control) ==> gen::count(g)+gen::steps(g,s)==0
        &&& offset(w.control,w.end)<call_position(w.control) ==> gen::count(g)+gen::steps(g,s)==0
        &&& !calls_generate(w.control) ==> gen::count(g)+gen::steps(g,s)==0
        &&& calls_generate(w.control) && offset(w.control,w.begin)<call_position(w.control)
            && call_position(w.control)<offset(w.control,w.end)
            ==> gen::count(g)+gen::steps(g,s)==child_full()
        &&& 0<child_position(g.begin,s.begin) && child_position(g.end,s.end)<child_full()
            ==> count(w)==0
    }),
{
    phases(w.control,w.begin,g.begin,s.begin);
    phases(w.control,w.end,g.end,s.end);
}
pub proof fn complete_invocation(c:Control,g:gen::Window,s:gen::StepOffsets)
    requires ordered(Window{control:c,begin:0,end:total(c)},g,s),
    ensures gen::count(g)+gen::steps(g,s)==if calls_generate(c) {2_015_148_178_841nat} else {0nat},
{
    child_extents();
    let w=Window{control:c,begin:0,end:total(c)};
    if calls_generate(c) {
        match (c.channel,c.result) {
            (Channel::Array,Outcome::ResponseOk)|(Channel::Array,Outcome::ErrorTag0)
            |(Channel::Array,Outcome::ErrorTag1)|(Channel::Array,Outcome::ErrorTag23)=>{},
            (Channel::List,Outcome::ResponseOk)|(Channel::List,Outcome::ErrorTag0)
            |(Channel::List,Outcome::ErrorTag1)|(Channel::List,Outcome::ErrorTag23)=>{},
            (Channel::Zero,Outcome::ResponseOk)|(Channel::Zero,Outcome::ErrorTag0)
            |(Channel::Zero,Outcome::ErrorTag1)|(Channel::Zero,Outcome::ErrorTag23)=>{},
            _=>{},
        }
        assert(0<call_position(c)<total(c));
    }
    projected_window(w,g,s);
}
pub proof fn cached_response()
    ensures ({
        let c=Control{vdso:None,ready_array:false,clock:Clock::CachedVdso,channel:Channel::Array,result:Outcome::ResponseOk,cancel:Cancellation::CachedBool,
            last_array_ref:false,drop_array:false};
        total(c)==10655 && total(Control{ready_array:true,..c})==10811
            && call_position(c)==8545 && call_position(Control{ready_array:true,..c})==8701
    }),
{}
// With the ready slot, cached cancellation and retained array reference,
// each reached call has a native summary. platform is the userspace work
// inside the selected clock provider; a direct syscall has no such body.
pub proof fn whole_ready_worker(dispatch:Clock,platform:nat)
    requires dispatch is CachedMissingSyscall ==> platform==0,
    ensures ({
        let c=Control{vdso:None,ready_array:true,clock:dispatch,channel:Channel::Array,result:Outcome::ResponseOk,
            cancel:Cancellation::CachedBool,last_array_ref:false,drop_array:false};
        let n=count(Window{control:c,begin:0,end:total(c)})+child_full()+platform;
        match dispatch {
            Clock::CachedVdso=>n==2_015_148_189_652+platform,
            Clock::CachedMissingSyscall=>n==2_015_148_189_661,
            Clock::CachedVdsoSyscall=>n==2_015_148_189_666+platform,
        }
    }),
{
    child_extents();
}
pub proof fn whole_ready_vdso(t:vdso::Trace)
    requires !(vdso::result(t) is Invalid),
    ensures ({
        let dispatch=if vdso::success(t) {Clock::CachedVdso} else {Clock::CachedVdsoSyscall};
        let c=Control{vdso:Some(t),ready_array:true,clock:dispatch,channel:Channel::Array,
            result:Outcome::ResponseOk,cancel:Cancellation::CachedBool,last_array_ref:false,drop_array:false};
        &&& clock_supported(c)
        &&& count(Window{control:c,begin:0,end:total(c)})+child_full()
            ==(if vdso::success(t) {2_015_148_189_652nat} else {2_015_148_189_666nat})+vdso::count(t)
    }),
{child_extents();}
pub proof fn consecutive(c:Control,start:nat,cut:nat,end:nat)
    requires start<=cut<=end,
    ensures count(Window{control:c,begin:start,end:cut})+count(Window{control:c,begin:cut,end})
        ==count(Window{control:c,begin:start,end}),
{}
}
