// Native user instructions from the complete 17-byte receipt gate through the
// decoder and write/exit loop. Kernel, I/O startup and signal handlers are outside.
use crate::{postcut_decode as frame, sealed_reader as reader};
use vstd::prelude::*;

verus! {

pub struct Window { pub replies:Seq<int>, pub begin:nat, pub end:nat }
pub enum ReturnClass { Complete, Interrupted, Short, Failed, Oversized, Exited }

pub open spec fn answer(bytes:Seq<u8>)->Option<Seq<u8>> {
    match frame::gated_frame(bytes) { Some(record)=>reader::text(record), None=>None }
}
pub open spec fn width(bytes:Seq<u8>)->nat { answer(bytes).unwrap_or(Seq::empty()).len() }
pub open spec fn status(bytes:Seq<u8>)->int { if answer(bytes).is_some() {0} else {65} }
pub open spec fn classify(cursor:reader::SidecarWriter,length:nat,n:int)->ReturnClass {
    let left=(length-cursor.sent) as nat;
    if cursor.exit.is_some() {ReturnClass::Exited}
    else if n==left {ReturnClass::Complete}
    else if n== -4 {ReturnClass::Interrupted}
    else if n<=0 {ReturnClass::Failed}
    else if n>left {ReturnClass::Oversized}
    else {ReturnClass::Short}
}
pub open spec fn classes(bytes:Seq<u8>,r:Seq<int>)->Seq<ReturnClass> decreases r.len() {
    if r.len()==0 {Seq::empty()} else {
        let prefix=r.drop_last();
        let cursor=reader::sidecar_writer(width(bytes),status(bytes),prefix);
        classes(bytes,prefix).push(classify(cursor,width(bytes),r.last()))
    }
}
pub open spec fn delta(class:ReturnClass)->nat {
    match class {
        ReturnClass::Complete=>8, ReturnClass::Interrupted=>7, ReturnClass::Failed=>12,
        ReturnClass::Short|ReturnClass::Oversized=>14, ReturnClass::Exited=>0,
    }
}
// 19 gate instructions, 23 before the decoder call, 46,107,066 inside the decoder.
// The decoder-return-to-loop prefix runs once before the first reply.
pub open spec fn gate_decoder()->nat { 19+23+46_107_066 }
pub open spec fn planned_cost(path:Seq<ReturnClass>)->nat decreases path.len() {
    if path.len()==0 {gate_decoder()+13} else {planned_cost(path.drop_last())+delta(path.last())}
}
pub open spec fn slice(total:nat,begin:nat,end:nat)->nat {
    let a=if begin<total {begin} else {total};
    let b=if end<total {end} else {total};
    (b-a) as nat
}
pub open spec fn window_count(bytes:Seq<u8>,w:Window)->nat {
    slice(gate_decoder()+reader::sidecar_writer(width(bytes),status(bytes),w.replies).cost,w.begin,w.end)
}
pub open spec fn public_window(path:Seq<ReturnClass>,begin:nat,end:nat)->nat {
    slice(planned_cost(path),begin,end)
}
pub proof fn refine_cost(bytes:Seq<u8>,r:Seq<int>)
    ensures gate_decoder()+reader::sidecar_writer(width(bytes),status(bytes),r).cost
        ==planned_cost(classes(bytes,r)),
    decreases r.len(),
{
    if r.len()>0 {
        let prefix=r.drop_last();
        refine_cost(bytes,prefix);
        let path=classes(bytes,r);
        assert(path.drop_last() =~= classes(bytes,prefix));
    }
}
pub proof fn refine_window(bytes:Seq<u8>,w:Window)
    requires bytes.len()==17,
    ensures window_count(bytes,w)==public_window(classes(bytes,w.replies),w.begin,w.end),
{ refine_cost(bytes,w.replies); }

pub proof fn same_window(left:Seq<u8>,l:Window,right:Seq<u8>,r:Window)
    requires left.len()==17, right.len()==17, l.begin==r.begin, l.end==r.end,
        classes(left,l.replies)==classes(right,r.replies),
    ensures window_count(left,l)==window_count(right,r),
{ refine_window(left,l); refine_window(right,r); }

// Linux returns zero for the zero-width pipe write and -EPIPE for a
// positive-width write to the same closed pipe. Both calls are terminal.
pub proof fn closed_reader(empty:Seq<u8>,nonempty:Seq<u8>)
    requires empty.len()==17, nonempty.len()==17, width(empty)==0, width(nonempty)>0,
    ensures
        gate_decoder()+reader::sidecar_writer(width(empty),status(empty),seq![0int]).cost==46_107_129,
        gate_decoder()+reader::sidecar_writer(width(nonempty),status(nonempty),seq![-32int]).cost==46_107_133,
{
    reveal_with_fuel(reader::sidecar_writer, 2);
    assert(seq![0int].drop_last() =~= Seq::<int>::empty());
    assert(seq![-32int].drop_last() =~= Seq::<int>::empty());
}

// The balanced candidate's loop still advances the same cursor and emits
// the same exit codes. Count from the first mov eax,1 in the write loop.
pub const BALANCED_PREFIX:u64=12;
pub const BALANCED_INTERRUPTED:u64=5;
pub const BALANCED_SHORT:u64=16;
pub const BALANCED_TERMINAL:u64=15;
pub open spec fn balanced_delta(class:ReturnClass)->nat {
    match class {
        ReturnClass::Interrupted=>BALANCED_INTERRUPTED as nat, ReturnClass::Short=>BALANCED_SHORT as nat,
        ReturnClass::Exited=>0,
        ReturnClass::Complete|ReturnClass::Failed|ReturnClass::Oversized=>BALANCED_TERMINAL as nat,
    }
}
pub open spec fn balanced_loop(bytes:Seq<u8>,r:Seq<int>)->nat decreases r.len() {
    if r.len()==0 {0} else {
        let p=r.drop_last();
        let s=reader::sidecar_writer(width(bytes),status(bytes),p);
        balanced_loop(bytes,p)+balanced_delta(classify(s,width(bytes),r.last()))
    }
}
// Even the raw returns, answer lengths and final dispositions may differ.
// The common retry schedule determines the total through either terminal.
pub proof fn balanced_terminal(bytes:Seq<u8>,p:Seq<int>,last:int)
    requires reader::retry_prefix(width(bytes),p), ({
        let s=reader::sidecar_writer(width(bytes),status(bytes),p);
        let left=(width(bytes)-s.sent) as nat;
        last!= -4 && (last<=0 || last>=left)
    }),
    ensures gate_decoder()+BALANCED_PREFIX as nat+balanced_loop(bytes,p.push(last))
        ==46_107_135+5*reader::interrupts(p)+16*(p.len()-reader::interrupts(p)),
{
    balanced_retries(bytes,p);
    reader::sidecar_retry_cost(width(bytes),status(bytes),p);
    assert(p.push(last).drop_last() =~= p);
}
pub proof fn balanced_retries(bytes:Seq<u8>,p:Seq<int>)
    requires reader::retry_prefix(width(bytes),p),
    ensures balanced_loop(bytes,p)==5*reader::interrupts(p)+16*(p.len()-reader::interrupts(p)),
    decreases p.len(),
{
    if p.len()>0 {
        let q=p.drop_last();
        balanced_retries(bytes,q);
        reader::sidecar_retry_cost(width(bytes),status(bytes),q);
        reader::sidecar_retry_cost(width(bytes),0,q);
    }
}

pub proof fn completed(bytes:Seq<u8>,retries:Seq<int>)
    requires bytes.len()==17, reader::retry_prefix(width(bytes),retries),
    ensures ({
        let initial=reader::sidecar_writer(width(bytes),status(bytes),retries);
        let r=retries.push((width(bytes)-initial.sent) as int);
        let final_state=reader::sidecar_writer(width(bytes),status(bytes),r);
        &&& final_state.exit==Some(status(bytes))
        &&& final_state.sent==width(bytes)
        &&& planned_cost(classes(bytes,r))==46_107_129+7*reader::interrupts(retries)
            +14*(retries.len()-reader::interrupts(retries))
    }),
{
    reader::sidecar_retry_cost(width(bytes),status(bytes),retries);
    let initial=reader::sidecar_writer(width(bytes),status(bytes),retries);
    refine_cost(bytes,retries.push((width(bytes)-initial.sent) as int));
}

// The running ELF fixes one profile before the epoch receives private input.
pub enum Profile { Original, Balanced }
pub open spec fn balanced_plan(classes:Seq<ReturnClass>)->nat decreases classes.len() {
    if classes.len()==0 {0} else {balanced_plan(classes.drop_last())+balanced_delta(classes.last())}
}
pub open spec fn raw_window(profile:Profile,bytes:Seq<u8>,w:Window)->nat {
    match profile {
        Profile::Original=>window_count(bytes,w),
        Profile::Balanced=>slice(gate_decoder()+BALANCED_PREFIX as nat+balanced_loop(bytes,w.replies),w.begin,w.end),
    }
}
pub open spec fn class_window(profile:Profile,path:Seq<ReturnClass>,begin:nat,end:nat)->nat {
    match profile {
        Profile::Original=>public_window(path,begin,end),
        Profile::Balanced=>slice(gate_decoder()+BALANCED_PREFIX as nat+balanced_plan(path),begin,end),
    }
}
pub proof fn balanced_plan_refines(bytes:Seq<u8>,r:Seq<int>)
    ensures balanced_loop(bytes,r)==balanced_plan(classes(bytes,r)),
    decreases r.len(),
{
    if r.len()>0 {
        balanced_plan_refines(bytes,r.drop_last());
        assert(classes(bytes,r).drop_last() =~= classes(bytes,r.drop_last()));
    }
}
pub proof fn normalize_window(profile:Profile,bytes:Seq<u8>,w:Window)
    requires bytes.len()==17,
    ensures raw_window(profile,bytes,w)==class_window(profile,classes(bytes,w.replies),w.begin,w.end),
{
    match profile {
        Profile::Original=>refine_window(bytes,w),
        Profile::Balanced=>balanced_plan_refines(bytes,w.replies),
    }
}

// Both observations are charged from entry to the same two instruction
// cuts. Each arm's write can have its own width, terminal result and status.
pub proof fn terminal_windows(a:Seq<u8>,b:Seq<u8>,ar:int,br:int,lo:nat,hi:nat)
    requires a.len()==17,b.len()==17,ar!= -4 && (ar<=0 || ar>=width(a)),
        br!= -4 && (br<=0 || br>=width(b)),
    ensures ({
        let wa=Window{replies:seq![ar],begin:lo,end:hi};
        let wb=Window{replies:seq![br],begin:lo,end:hi};
        let plan=class_window(Profile::Balanced,seq![ReturnClass::Complete],lo,hi);
        &&& raw_window(Profile::Balanced,a,wa)==plan && raw_window(Profile::Balanced,b,wb)==plan
        &&& class_window(Profile::Balanced,classes(a,wa.replies),lo,hi)==
            class_window(Profile::Balanced,classes(b,wb.replies),lo,hi)
        &&& plan==slice(46_107_135,lo,hi)
    })
{
    let empty=Seq::<int>::empty();
    balanced_terminal(a,empty,ar);
    balanced_terminal(b,empty,br);
    assert(empty.push(ar) =~= seq![ar]);
    assert(empty.push(br) =~= seq![br]);
    let public=seq![ReturnClass::Complete];
    assert(public.drop_last() =~= seq![]);
    assert(balanced_plan(public)==15) by {
        reveal_with_fuel(balanced_plan,2);
    }
    assert(reader::interrupts(empty)==0);
    assert(gate_decoder()+BALANCED_PREFIX as nat+balanced_loop(a,seq![ar])==46_107_135);
    assert(gate_decoder()+BALANCED_PREFIX as nat+balanced_loop(b,seq![br])==46_107_135);
    normalize_window(Profile::Balanced,a,Window{replies:seq![ar],begin:lo,end:hi});
    normalize_window(Profile::Balanced,b,Window{replies:seq![br],begin:lo,end:hi});
}

}
