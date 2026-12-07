//! Count the original enrolled Flight's accepted peer read and native sender settlement.
use vstd::prelude::*;
use confined_boundary::{noise_nk::Primitives,stream::{Raw,Step}};
use crate::{frontier::*, forward::PublicPort,wire_port::Read,flights::session::split::{Prefix,
    physical::{ReadEvent,overlap::{Completion,Flight}}}};
verus! {
pub open spec fn current<P:Primitives,W:Raw,R:Raw>(f:&Flight<P,W,R>)->State {
    State{returned:f.physical().accepted() as nat,received:f.seen() as nat,
        outstanding:Some((f.physical().buffer().wire().len()-f.physical().accepted()) as nat)}
}
pub proof fn reached<P:Primitives,W:Raw,R:Raw>(f:&Flight<P,W,R>,log:Seq<Event>)
    requires f.valid(),scan(log)==Some(current(f)),
    ensures reachable(log,at(current(f),f.kernel() as nat)),
{
    f.frontier();complete(log,current(f),f.kernel() as nat);
}
pub fn peer<P:Primitives,W:Raw,R:Raw,H:PublicPort<Command=Prefix>>(
    f:&mut Flight<P,W,R>,h:&mut H,k:Read,returned:bool,data:Vec<u8>,scratch:Vec<u8>,Ghost(log):Ghost<Seq<Event>>
)->(out:ReadEvent)
    requires old(f).valid(),scan(log)==Some(current(old(f))),data.len()==k.budget,scratch.len()==k.budget,
    ensures *final(h)==*old(h),
        out matches ReadEvent::Bytes(bytes) ==> {
            let next=State{received:final(f).seen() as nat,..current(old(f))};let rows=log.push(Event::PeerReturn(bytes.len() as nat));
            &&& bytes@==old(f).physical().buffer().wire().subrange(k.offset as int,(k.offset+bytes.len()) as int)
            &&& scan(rows)==Some(next) && reachable(rows,at(next,final(f).kernel() as nat))
        },
        (out is Pending || out is Refused) ==> *final(f)==*old(f) && scan(log.push(Event::Wait))==scan(log),
{
    proof {f.frontier();}
    let result=f.read(h,k,returned,data,scratch);
    proof {
        if let ReadEvent::Bytes(bytes)=&result {
            f.frontier();
            let rows=log.push(Event::PeerReturn(bytes.len() as nat));assert(rows.drop_last() =~= log);
            let next=State{received:f.seen() as nat,..current(old(f))};
            assert(scan(rows)==Some(next));complete(rows,next,f.kernel() as nat);
        } else {assert(log.push(Event::Wait).drop_last() =~= log);}
    }
    result
}
pub open spec fn sent(step:Step)->nat {match step {Step::Progress(n)=>n as nat,_=>0}}
pub fn settle<P:Primitives,W:Raw,R:Raw,H:PublicPort<Command=Prefix>>(
    f:Flight<P,W,R>,h:&mut H,returned:bool,Ghost(log):Ghost<Seq<Event>>
)->(out:Completion<P,W,R>)
    requires f.valid(),scan(log)==Some(current(&f)),
    ensures *final(h)==*old(h),
        out matches Completion::Pending(open) ==> open==f && scan(log.push(Event::Wait))==scan(log),
        out matches Completion::Matched(s,j,step) ==> {
            let rows=log.push(Event::SenderReturn(sent(step)));
            let next=State{returned:s.accepted() as nat,received:s.buffer().offset() as nat,outstanding:None};
            &&& scan(rows)==Some(next) && reachable(rows,at(next,s.accepted() as nat))
            &&& j.history()==f.history() && s.buffer().offset()==f.seen()
        },
{
    proof {f.frontier();}
    let result=f.complete(h,returned);
    proof {
        if let Completion::Matched(s,_,step)=&result {
            let rows=log.push(Event::SenderReturn(sent(*step)));assert(rows.drop_last() =~= log);
            match step {Step::Progress(_)=>{},Step::Failed=>{},Step::Interrupted=>{}}
            let next=State{returned:s.accepted() as nat,received:s.buffer().offset() as nat,outstanding:None};
            assert(scan(rows)==Some(next));complete(rows,next,s.accepted() as nat);
        } else {assert(log.push(Event::Wait).drop_last() =~= log);}
    }
    result
}
}
