//! User instructions inside the three enrolled native stage functions only.
//! A submitted syscall is charged once, including while the kernel is servicing it.
use crate::{checked_slot_reads as reads,mailbox_pipe as fifo,staged_source as source};
use vstd::prelude::*;

verus! {
pub const READ_NORMAL:u64=21;
pub const GATE:u64=6;
pub const WRITE:u64=9;
pub const RETRY:u64=4;
pub const DATA_TRAP:u64=4;
pub const EOF_TRAP:u64=13;
pub const WRITE_TRAP:u64=3;
pub struct Retries { pub data:nat, pub eof:nat, pub write:nat }
pub enum Cut { Entry, DataPending(nat), EofPending(nat), Buffered, Qualified, WritePending(nat), Terminal }
pub open spec fn legal(r:Retries,c:Cut)->bool {
    match c { Cut::DataPending(k)=>k<=r.data, Cut::EofPending(k)=>k<=r.eof,
              Cut::WritePending(k)=>k<=r.write, _=>true }
}

// Each -EINTR traverses mov/xor, syscall, cmp, je before the next attempt.
pub open spec fn ordinary(r:Retries,c:Cut)->nat {
    match c {
        Cut::Entry=>0, Cut::DataPending(k)=>4+4*k,
        Cut::EofPending(k)=>13+4*(r.data+k),
        Cut::Buffered=>21+4*(r.data+r.eof),
        Cut::Qualified=>27+4*(r.data+r.eof),
        Cut::WritePending(k)=>30+4*(r.data+r.eof+k),
        Cut::Terminal=>36+4*(r.data+r.eof+r.write),
    }
}
pub open spec fn read_end(data:int,eof:int,r:Retries)->nat {
    if data<0 {10+RETRY as nat*r.data} else {
        let prefix=RETRY as nat*(r.data+r.eof);
        if eof!=0 {19+prefix} else {READ_NORMAL as nat+prefix}
    }
}
pub open spec fn forbidden(width:nat,receipt:bool)->bool { width!=0 && !receipt }
pub open spec fn complete(width:nat,returned:int)->bool { returned==width as int }

// In order to reach the write the C caller must have accepted both the
// native read and the native gate. Short and error write returns share the
// same setne/movzx suffix as successful writes.
pub open spec fn native_count(data:int,eof:int,receipt:bool,returned:int,r:Retries,c:Cut)->Option<nat> {
    let staged=data>=0 && data<=1024 && eof==0;
    let allowed=staged && !forbidden(data as nat,receipt);
    let buffered=read_end(data,eof,r);
    if !legal(r,c) { None } else { match c {
        Cut::Entry=>Some(0), Cut::DataPending(k)=>Some(DATA_TRAP as nat+RETRY as nat*k),
        Cut::EofPending(k)=>if data>=0 {Some(EOF_TRAP as nat+RETRY as nat*(r.data+k))} else {None},
        Cut::Buffered=>Some(buffered),
        Cut::Qualified=>if staged {Some(buffered+GATE as nat)} else {None},
        Cut::WritePending(k)=>if allowed {Some(buffered+GATE as nat+WRITE_TRAP as nat+RETRY as nat*k)} else {None},
        Cut::Terminal=>if allowed && returned!= -4 {Some(buffered+GATE as nat+WRITE as nat+RETRY as nat*r.write)} else {None},
    }}
}

pub proof fn native_cut(width:nat,receipt:bool,returned:int,r:Retries,c:Cut)
    requires width<=1024, !forbidden(width,receipt), returned!= -4, legal(r,c),
    ensures native_count(width as int,0,receipt,returned,r,c)==Some(ordinary(r,c)),
            !receipt ==> width==0,
{ match c {Cut::Entry=>{},Cut::DataPending(_)=>{},Cut::EofPending(_)=>{},Cut::Buffered=>{},
           Cut::Qualified=>{},Cut::WritePending(_)=>{},Cut::Terminal=>{}} }

pub proof fn closed_cut<H>(ticks:Seq<reads::Tick<H>>,frame:Option<Seq<u8>>,limit:nat,
                            receipt:bool,returned:int,r:Retries,c:Cut)
    requires reads::run(ticks,frame).closed,reads::run(ticks,frame).seen.len()==0,
             limit>0,limit>=reads::run(ticks,frame).published,reads::run(ticks,frame).published<=1024,
             receipt || reads::run(ticks,frame).published==0,returned!= -4,legal(r,c),
    ensures ({
        let s=reads::run(ticks,frame);
        let body=reads::body(frame);
        let first=reads::observe(s,None,fifo::Probe::Read(1025),fifo::Return::Ordinary(limit),body).1;
        let data=reads::bytes(first);
        let after=reads::State{seen:data,..s};
        let second=reads::observe(after,None,fifo::Probe::Read(1),fifo::Return::Ordinary(1),body).1;
        &&& second==Some(fifo::Reply::Eof)
        &&& data==body.take(s.published as int)
        &&& native_count(data.len() as int,0,receipt,returned,r,c)==Some(ordinary(r,c))
        &&& complete(data.len(),returned) == (returned==s.published as int)
    })
{
    source::closed_source_reads(ticks,frame,limit);
    reads::stopped_reads(ticks,frame);
    native_cut(reads::run(ticks,frame).published,receipt,returned,r,c);
}

// Coordinates count only instructions in these three native PC ranges in
// one invocation. Intervening Python, waiting and kernel execution freeze
// this coordinate. None contributes zero for epochs without this component.
pub struct Window {pub width:nat,pub receipt:bool,pub returned:int,pub retries:Retries,
                   pub through:Cut,pub begin:nat,pub end:nat}
pub open spec fn supported(w:Option<Window>)->bool {
    match w { None=>true,Some(x)=>x.width<=1024 && !forbidden(x.width,x.receipt) && x.returned!= -4
        && legal(x.retries,x.through) && x.begin<=x.end && x.end<=ordinary(x.retries,x.through) }
}
pub open spec fn span(n:nat,b:nat,e:nat)->nat {
    ((if e<n {e} else {n})-(if b<n {b} else {n})) as nat
}
pub open spec fn raw(w:Option<Window>)->nat {
    match w {None=>0,Some(x)=>match native_count(x.width as int,0,x.receipt,x.returned,x.retries,x.through) {
        None=>0,Some(n)=>span(n,x.begin,x.end),
    }}
}
pub open spec fn scheduled(w:Option<Window>)->nat {
    match w {None=>0,Some(x)=>span(ordinary(x.retries,x.through),x.begin,x.end)}
}
pub proof fn normalize(w:Option<Window>)
    requires supported(w), ensures raw(w)==scheduled(w),
{
    if let Some(x)=w {native_cut(x.width,x.receipt,x.returned,x.retries,x.through);}
}
pub proof fn ledger(n:nat,a:nat,b:nat,c:nat)
    requires a<=b<=c, ensures span(n,a,b)+span(n,b,c)==span(n,a,c),
{}

// CPython/libffi call boundary through the terminal native return, before
// Python obtains State.used. Descriptor and address numbers remain explicit.
pub struct Handles {pub source_fd:int,pub output_fd:int,pub address:nat}
pub enum Boundary {
    ReadArgs(int,nat), ReadStatus(int),
    GateArgs(nat,bool), GateStatus(int),
    WriteArgs(int,nat), WriteStatus(int),
}
pub open spec fn ffi(h:Handles,data:int,eof:int,receipt:bool,returned:int)->Seq<Boundary> {
    let began=seq![Boundary::ReadArgs(h.source_fd,h.address)];
    if data<0 || data>1024 || eof!=0 {began.push(Boundary::ReadStatus(-1))} else {
        let read=began.push(Boundary::ReadStatus(0)).push(Boundary::GateArgs(h.address,receipt));
        if forbidden(data as nat,receipt) {read.push(Boundary::GateStatus(1))} else {
            read.push(Boundary::GateStatus(0)).push(Boundary::WriteArgs(h.output_fd,h.address))
                .push(Boundary::WriteStatus(if complete(data as nat,returned) {0} else {1}))
        }
    }
}
// For one role and fixed external continuation outcomes (receipt availability,
// optional sender wait and cancellation) discard a suffix at any common stop.
// Equality includes every scalar supplied to the FFI, given common handles.
pub proof fn same_ffi(h:Handles,a:int,ae:int,b:int,be:int,receipt:bool,ar:int,br:int,cut:nat)
    requires a!= -4,b!= -4,ae!= -4,be!= -4,ar!= -4,br!= -4,
        (0<=a<=1024 && ae==0)==(0<=b<=1024 && be==0),
        0<=a<=1024 && ae==0 ==> forbidden(a as nat,receipt)==forbidden(b as nat,receipt),
        0<=a<=1024 && ae==0 && !forbidden(a as nat,receipt) ==>
            complete(a as nat,ar)==complete(b as nat,br),
        cut<=ffi(h,a,ae,receipt,ar).len(),
    ensures ffi(h,a,ae,receipt,ar)==ffi(h,b,be,receipt,br),
            ffi(h,a,ae,receipt,ar).take(cut as int)==ffi(h,b,be,receipt,br).take(cut as int),
{}
pub proof fn allowed_ffi(h:Handles,width:nat,receipt:bool)
    requires width<=1024, receipt || width==0,
    ensures ffi(h,width as int,0,receipt,width as int)==seq![
        Boundary::ReadArgs(h.source_fd,h.address),Boundary::ReadStatus(0),
        Boundary::GateArgs(h.address,receipt),Boundary::GateStatus(0),
        Boundary::WriteArgs(h.output_fd,h.address),Boundary::WriteStatus(0)],
{}

// The v7 stage records only a successful terminal status. Replay can
// separately recover the recipient's private width from an EOF-closed stream.
pub open spec fn completion_marker(t:Seq<Boundary>)->Option<bool> {
    if t.len()>0 && t.last()==Boundary::WriteStatus(0) {Some(true)} else {None}
}
pub proof fn marker_status(h:Handles,data:int,eof:int,receipt:bool,returned:int)
    requires data!= -4,eof!= -4,returned!= -4,
    ensures completion_marker(ffi(h,data,eof,receipt,returned))==
        (if 0<=data<=1024 && eof==0 && (receipt || data==0) && returned==data {
            Some(true)
        } else {None}),
{}
} // verus!
