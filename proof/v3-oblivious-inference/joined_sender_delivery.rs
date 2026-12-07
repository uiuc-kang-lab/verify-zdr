//! The cover supervisor's frozen private record through the joined sender wait.
#[path = "mailbox_owner.rs"]
mod owner;
use vstd::prelude::*;

verus! {

// These are semantic cuts. A public clock sample, syscall, stop or error may
// intervene at any cut. WriteAccepted is kernel insertion. SendRecorded is
// reached only after the full 16-byte return and its local timestamp store.
pub enum Cut {
    Receipt { credentialed: bool, bit: bool },
    GatePassed, WaitResult(bool), ChildStatus(int), WriteAccepted,
    SendRecorded, Announce, ReadRecord, WriterFailed, ReaderFailed, Other,
}
pub enum Phase { Receiving, AtGate, Waiting, Joining, Writing, InKernel, Recorded, Announced, End }
pub struct State {
    pub phase: Phase,
    pub accepted: Option<Seq<u8>>, // insertion history, including a subsequently drained packet
    pub delivered: Option<Seq<u8>>,
    pub reader_open: bool,
}
pub open spec fn initial() -> State {
    State { phase:Phase::Receiving, accepted:None, delivered:None, reader_open:true }
}
pub open spec fn step(s:State,event:Cut,frozen:Option<Seq<u8>>) -> State {
    match (s.phase,event) {
        (_,Cut::ReaderFailed) => State {reader_open:false,..s},
        (Phase::Receiving,Cut::Receipt {credentialed,bit}) => State {
            phase:if credentialed && bit && frozen.is_some() {Phase::AtGate} else {Phase::End},..s},
        (Phase::AtGate,Cut::GatePassed) => State {phase:Phase::Waiting,..s},
        (Phase::Waiting,Cut::WaitResult(ready)) => State {
            phase:if ready {Phase::Joining} else {Phase::End},..s},
        (Phase::Joining,Cut::ChildStatus(code)) => State {
            phase:if code==0 {Phase::Writing} else {Phase::End},..s},
        (Phase::Writing,Cut::WriteAccepted) => State {phase:Phase::InKernel,accepted:frozen,..s},
        (Phase::InKernel,Cut::SendRecorded) => State {phase:Phase::Recorded,..s},
        (Phase::Recorded,Cut::Announce) => State {phase:Phase::Announced,..s},
        (Phase::Announced,Cut::ReadRecord) if s.reader_open =>
            State {phase:Phase::End,delivered:s.accepted,reader_open:false,..s},
        // The finally announcement on receiver failure cannot authorize a
        // read without a recorded send. A recorded success keeps its normal
        // announcement path; the writer has no more fallible delivery steps.
        (Phase::Receiving | Phase::AtGate | Phase::Waiting | Phase::Joining |
         Phase::Writing | Phase::InKernel,Cut::WriterFailed) => State {phase:Phase::End,..s},
        _ => s,
    }
}
pub open spec fn run(cuts:Seq<Cut>,frozen:Option<Seq<u8>>) -> State decreases cuts.len() {
    if cuts.len()==0 {initial()} else {step(run(cuts.drop_last(),frozen),cuts.last(),frozen)}
}
pub open spec fn shape(s:State) -> (Phase,bool,bool,bool) {
    (s.phase,s.accepted.is_some(),s.delivered.is_some(),s.reader_open)
}

pub proof fn receipt_order(cuts:Seq<Cut>,frozen:Option<Seq<u8>>)
    ensures ({
        let s=run(cuts,frozen);
        &&& s.phase is Receiving ==> s.accepted.is_none()
        &&& s.delivered.is_some() ==> s.phase is End
        &&& s.accepted.is_some() ==> s.accepted==frozen
        &&& s.delivered.is_some() ==> s.delivered==s.accepted && !s.reader_open
        &&& (s.phase is InKernel || s.phase is Recorded || s.phase is Announced) ==> s.accepted.is_some()
        &&& (s.phase is AtGate || s.phase is Waiting || s.phase is Joining || s.phase is Writing)
            ==> frozen.is_some() && s.accepted.is_none()
        &&& s.accepted.is_some() || s.phase is Writing ==> cuts.contains(Cut::ChildStatus(0))
        &&& s.accepted.is_some() || s.phase is Writing || s.phase is Joining ==> cuts.contains(Cut::WaitResult(true))
        &&& s.accepted.is_some() || s.phase is Writing || s.phase is Joining || s.phase is Waiting
            ==> cuts.contains(Cut::GatePassed)
        &&& s.accepted.is_some() || s.phase is Writing || s.phase is Joining || s.phase is Waiting || s.phase is AtGate
            ==> cuts.contains(Cut::Receipt {credentialed:true,bit:true})
        &&& s.phase is Recorded || s.phase is Announced || s.delivered.is_some() ==> cuts.contains(Cut::SendRecorded)
        &&& s.phase is Announced || s.delivered.is_some() ==> cuts.contains(Cut::Announce)
    })
    decreases cuts.len(),
{
    if cuts.len()>0 {
        let prefix=cuts.drop_last();
        receipt_order(prefix,frozen);
        assert(prefix.push(cuts.last()) =~= cuts);
        assert forall|c:Cut| prefix.contains(c) || c==cuts.last() implies cuts.contains(c) by {
            if prefix.contains(c) {
                let i=choose|i:int| 0<=i<prefix.len() && prefix[i]==c;
                assert(cuts[i]==c);
            } else {assert(cuts[cuts.len() as int-1]==c);}
        }
    }
}

// Byte values affect none of the control decisions in this delivery segment.
// Stops before insertion, between insertion and return, or after a reader
// timeout retain different shapes. Other observable effects can distinguish
// any of them, including the elapsed time to reach the same phase.
pub proof fn shape_under_replacement(cuts:Seq<Cut>,x:Option<Seq<u8>>,y:Option<Seq<u8>>)
    requires x.is_some()==y.is_some(),
    ensures shape(run(cuts,x))==shape(run(cuts,y)),
    decreases cuts.len(),
{
    if cuts.len()>0 {shape_under_replacement(cuts.drop_last(),x,y);}
}

pub proof fn stopped_frozen_delivery(before:Seq<owner::Step>,query:int,ticket:bool,
    later:Seq<owner::Step>,cuts:Seq<Cut>)
    requires query>=0, owner::run(before).bit.is_none(),
    ensures ({
        let after=owner::run(before.push(owner::Step::Cutoff(query,ticket))+later);
        let s=run(cuts,owner::joined_record(after,true));
        &&& s.accepted.is_some() ==> ticket && owner::run(before).registered.is_some()
            && s.accepted==Some(owner::run(before).registered.unwrap().1)
            && owner::valid_candidate(owner::run(before).registered.unwrap().0,s.accepted.unwrap())
        &&& s.delivered.is_some() ==> s.delivered==s.accepted && cuts.contains(Cut::ChildStatus(0))
            && cuts.contains(Cut::WaitResult(true)) && cuts.contains(Cut::SendRecorded)
            && cuts.contains(Cut::Announce)
    }),
{
    owner::frozen_release(before,query,ticket,later,true);
    let after=owner::run(before.push(owner::Step::Cutoff(query,ticket))+later);
    receipt_order(cuts,owner::joined_record(after,true));
}

// Compare the record handed to the addressed decoder in two executions.
// Their public states, tapes, owner scheduling, failed operations, and
// reader progress need not coincide. One arm may finish while the other
// is still pending even when both have already enqueued their records.
pub proof fn private_record_difference(l:Seq<Cut>,r:Seq<Cut>,x:Option<Seq<u8>>,y:Option<Seq<u8>>)
    ensures ({
        let a=run(l,x).delivered;
        let b=run(r,y).delivered;
        (a!=b)==(a.is_some()!=b.is_some() || (a.is_some() && b.is_some() && x!=y))
    })
{
    receipt_order(l,x);
    receipt_order(r,y);
}

// On the modeled successful addressed handoff the actual registered record
// satisfies the enrolled worker's specification for this request. A proof
// instantiating the worker contract can choose its exact evaluator output.
pub proof fn genuine_at_reader(before:Seq<owner::Step>,query:int,ticket:bool,
    later:Seq<owner::Step>,cuts:Seq<Cut>,expected:Seq<u8>)
    requires query>=0, owner::run(before).bit.is_none(),
        owner::run(before).registered.is_some() ==> owner::run(before).registered.unwrap().1==expected,
    ensures ({
        let after=owner::run(before.push(owner::Step::Cutoff(query,ticket))+later);
        let result=run(cuts,owner::joined_record(after,true)).delivered;
        result.is_some() ==> ticket && result==Some(expected)
    })
{
    stopped_frozen_delivery(before,query,ticket,later,cuts);
}

// At a host-selected stop the datagram can already be queued before the
// writer records success. Its payload stays on the addressed interface.
// Failure after that insertion can leave the private consumer without a reply.
pub proof fn pending_write(record:Seq<u8>)
    ensures ({
        let cuts=seq![Cut::Receipt{credentialed:true,bit:true},Cut::GatePassed,Cut::WaitResult(true),
                      Cut::ChildStatus(0),Cut::WriteAccepted];
        &&& run(cuts,Some(record)).accepted==Some(record)
        &&& run(cuts,Some(record)).delivered.is_none()
        &&& run(cuts+seq![Cut::WriterFailed,Cut::Announce,Cut::ReadRecord],Some(record)).delivered.is_none()
        &&& run(cuts+seq![Cut::SendRecorded,Cut::Announce,Cut::ReadRecord],Some(record)).delivered==Some(record)
    }),
{
    reveal_with_fuel(run,10);
}
}
