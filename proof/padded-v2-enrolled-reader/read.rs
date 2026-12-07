//! Lower one original nonblocking read outcome to an enrolled prompt notice.
use crate::{notice_count, prompt_gate as gate, wire::{self,Status}, wire_gate::WireGate};
use vstd::prelude::*;

verus! {

pub const READ_LIMIT:usize=64;
pub enum Poll<'a> { Bytes(&'a [u8]), Eof, Wait, Failed }
#[derive(Copy,Clone)]
pub enum PollStatus { Open, Closed, Invalid, Failed }

pub open spec fn valid_poll(p:Poll) -> bool {
    p matches Poll::Bytes(b) ==> 0<b.len()<=READ_LIMIT
}

pub open spec fn funded(s:WireGate) -> bool {
    s.live() ==> s.input().len()<=wire::MAX_FRAME
}

pub open spec fn room(s:WireGate) -> nat {
    if s.live() { (wire::MAX_FRAME-s.input().len()) as nat } else { 0 }
}

pub open spec fn byte_budget(s:WireGate) -> nat { READ_LIMIT as nat+room(s) }
pub open spec fn positive_budget(s:WireGate) -> nat { 1+room(s) }
pub open spec fn size(p:Poll) -> nat { match p { Poll::Bytes(b)=>b@.len(), _=>0 } }

proof fn prefix_length(address:u64,bytes:Seq<u8>)
    requires !(wire::classify(address,bytes) is Stopped),
    ensures bytes.len()<=wire::MAX_FRAME,
{
    wire::full_u64(address);
    assert(wire::line(address as nat,true).len()<=wire::MAX_FRAME);
    assert(wire::line(address as nat,false).len()<=wire::MAX_FRAME);
}

pub struct GateView {
    pub address:u64, pub active:bool, pub input:Seq<u8>, pub slots:Seq<gate::Gate>,
}

pub open spec fn view(s:WireGate) -> GateView {
    GateView { address:s.address(),active:s.live(),input:s.input(),slots:s.slots() }
}

pub open spec fn next_view(s:WireGate,p:Poll) -> GateView {
    let v=view(s);
    match p {
        Poll::Wait=>v,
        Poll::Failed=>GateView{active:false,..v},
        Poll::Eof=>GateView{active:s.current() is Complete,..v},
        Poll::Bytes(b)=>if !v.active { v } else {
            let input=v.input+b@;
            let status=wire::classify(v.address,input);
            GateView{active:!(status is Stopped),input,
                slots:crate::wire_gate::receive_slots(v.slots,s.parsed(),status),..v}
        },
    }
}

pub struct Amount {
    pub bytes:nat, pub positives:nat, pub notices:nat,
}

pub open spec fn zero() -> Amount { Amount{bytes:0,positives:0,notices:0} }

pub open spec fn allowance(s:WireGate,reader_open:bool) -> Amount {
    if reader_open { Amount {bytes:byte_budget(s),positives:positive_budget(s),
                            notices:notice_count::pending(s.current())} }
    else {zero()}
}

pub open spec fn charge(p:Poll, event:Option<gate::Notice>) -> Amount {
    Amount {bytes:size(p),positives:if p is Bytes {1} else {0},notices:notice_count::count(event)}
}

pub open spec fn within(before:Amount, spent:Amount, after:Amount) -> bool {
    &&& spent.bytes+after.bytes<=before.bytes
    &&& spent.positives+after.positives<=before.positives
    &&& spent.notices+after.notices<=before.notices
}

pub fn apply(stream:&mut WireGate,poll:Poll) -> (out:(PollStatus,Option<gate::Notice>))
    requires old(stream).valid(), funded(*old(stream)),valid_poll(poll),
    ensures final(stream).valid(), funded(*final(stream)),view(*final(stream))==next_view(*old(stream),poll),
        within(allowance(*old(stream),true),charge(poll,out.1),allowance(*final(stream),out.0 is Open)),
        out.0==match poll {
            Poll::Wait=>PollStatus::Open, Poll::Failed=>PollStatus::Failed,
            Poll::Eof=>if old(stream).current() is Pending && old(stream).input().len()>0 {PollStatus::Invalid} else {PollStatus::Closed},
            Poll::Bytes(b)=>if old(stream).live() && !(wire::classify(old(stream).address(),old(stream).input()+b@) is Stopped) {
                PollStatus::Open
            } else { PollStatus::Invalid },
        },
        out.1==match poll {
            Poll::Bytes(_) => match (old(stream).current(),final(stream).current()) {
                (Status::Pending,Status::Complete(bit))=>Some(gate::Notice{session:0,accepted:bit}), _=>None,
            },
            _=>None,
        },
        out.1 matches Some(n) ==> final(stream).input()==wire::line(old(stream).address() as nat,n.accepted),
        poll is Wait ==> *final(stream)==*old(stream),
        poll is Eof ==> final(stream).slots()==old(stream).slots()
            && final(stream).live()==(old(stream).current() is Complete),
        poll is Failed ==> !final(stream).live(),
        poll matches Poll::Bytes(b) ==> final(stream).current()==if old(stream).live() {
            wire::classify(old(stream).address(),old(stream).input()+b@)
        } else { Status::Stopped },
        notice_count::count(out.1)+notice_count::pending(final(stream).current())<=notice_count::pending(old(stream).current()),
        size(poll)+(if out.0 is Open {byte_budget(*final(stream))} else {0})<=byte_budget(*old(stream)),
        (if poll is Bytes {1nat} else {0nat})+(if out.0 is Open {positive_budget(*final(stream))} else {0})<=positive_budget(*old(stream)),
{
    match poll {
        Poll::Wait => (PollStatus::Open,None),
        Poll::Failed => { stream.stop(); (PollStatus::Failed,None) }
        Poll::Eof => {
            let partial=stream.has_partial();
            stream.eof();
            (if partial { PollStatus::Invalid } else { PollStatus::Closed },None)
        }
        Poll::Bytes(bytes) => {
            let ghost before=stream.input();
            let (status,event)=notice_count::feed(stream,bytes);
            proof { if stream.live() {prefix_length(stream.address(),before+bytes@);} }
            (match status { Status::Stopped=>PollStatus::Invalid,_=>PollStatus::Open },event)
        }
    }
}

pub struct Row { pub before:Amount, pub spent:Amount, pub after:Amount }

pub open spec fn follows(rows:Seq<Row>, start:Amount) -> bool decreases rows.len() {
    if rows.len()==0 { true } else {
        let p=rows.drop_last(); let r=rows.last();
        &&& follows(p,start)
        &&& r.before==(if p.len()>0 {p.last().after} else {start})
        &&& within(r.before,r.spent,r.after)
    }
}

pub open spec fn total(rows:Seq<Row>) -> Amount decreases rows.len() {
    if rows.len()==0 { zero() } else {
        let a=total(rows.drop_last()); let b=rows.last().spent;
        Amount{bytes:a.bytes+b.bytes,positives:a.positives+b.positives,notices:a.notices+b.notices}
    }
}

pub proof fn finite_reads(rows:Seq<Row>,start:Amount)
    requires follows(rows,start),
    ensures within(start,total(rows),if rows.len()==0 {start} else {rows.last().after}),
    decreases rows.len(),
{
    if rows.len()>0 {finite_reads(rows.drop_last(),start);}
}

pub proof fn enrolled(s:WireGate,rows:Seq<Row>)
    requires s.valid(),s.input().len()==0,s.live(),follows(rows,allowance(s,true)),
    ensures total(rows).bytes<=114, total(rows).positives<=51, total(rows).notices<=1,
{
    finite_reads(rows,allowance(s,true));
}

pub fn select(stream:&mut WireGate,address:u64)->(out:gate::Decision)
    requires old(stream).valid(),
    ensures final(stream).valid(),funded(*final(stream))==funded(*old(stream)),
        allowance(*final(stream),true)==allowance(*old(stream),true),
        (final(stream).slots(),out)==if old(stream).live() && address==old(stream).address() {
            gate::act(old(stream).slots(),gate::Stimulus::Select(0))
        } else { (old(stream).slots(),gate::Decision::Wait) },
{
    stream.select(address)
}

} // verus!
