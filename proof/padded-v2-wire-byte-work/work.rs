//! Total prompt-parser byte transitions on one enrolled stream.
use crate::{wire::{self,Status}, wire_gate::WireGate};
use vstd::prelude::*;

verus! {

pub open spec fn funded(stream:WireGate) -> bool {
    stream.live() ==> stream.input().len()<=wire::MAX_FRAME
}

pub open spec fn remaining(stream:WireGate) -> nat {
    if stream.live() { (2*wire::MAX_FRAME-stream.input().len()) as nat } else { 0 }
}

// The pinned Decoder::feed body checks the oversized branch before any byte
// update. Its instrumented, verified loop counts exactly one push per iteration.
pub open spec fn updates(live:bool, size:nat) -> nat {
    if live && size<=wire::MAX_FRAME { size } else { 0 }
}

proof fn line_length(address:u64,bit:bool)
    ensures wire::line(address as nat,bit).len()<=wire::MAX_FRAME,
{
    wire::full_u64(address);
    if bit {} else {}
}

proof fn accepted_prefix(address:u64, bytes:Seq<u8>)
    requires !(wire::classify(address,bytes) is Stopped),
    ensures bytes.len()<=wire::MAX_FRAME,
{
    line_length(address,true);
    line_length(address,false);
}

pub fn feed(stream:&mut WireGate,bytes:&[u8])->(out:Status)
    requires old(stream).valid(), funded(*old(stream)),
    ensures final(stream).valid(), out==final(stream).current(), funded(*final(stream)),
        out==if old(stream).live() {wire::classify(old(stream).address(),old(stream).input()+bytes@)} else {Status::Stopped},
        remaining(*final(stream))+updates(old(stream).live(),bytes@.len())<=remaining(*old(stream)),
{
    let ghost original=stream.input();
    let result=stream.feed(bytes);
    proof {
        if stream.live() { accepted_prefix(stream.address(),original+bytes@); }
    }
    result
}

pub fn start(address:u64) -> (out:WireGate)
    ensures out.valid(), funded(out), out.address()==address, remaining(out)==100,
{
    WireGate::start(address)
}

pub fn eof(stream:&mut WireGate) -> (out:Status)
    requires old(stream).valid(), funded(*old(stream)),
    ensures final(stream).valid(), funded(*final(stream)), out==final(stream).current(),
        remaining(*final(stream))<=remaining(*old(stream)),
{
    stream.eof()
}

pub fn stop(stream:&mut WireGate)
    requires old(stream).valid(),
    ensures final(stream).valid(), funded(*final(stream)), remaining(*final(stream))==0,
{
    stream.stop();
}

pub fn select(stream:&mut WireGate,address:u64) -> (out:crate::prompt_gate::Decision)
    requires old(stream).valid(), funded(*old(stream)),
    ensures final(stream).valid(), funded(*final(stream)), remaining(*final(stream))==remaining(*old(stream)),
        (final(stream).slots(),out)==if old(stream).live() && address==old(stream).address() {
            crate::prompt_gate::act(old(stream).slots(),crate::prompt_gate::Stimulus::Select(0))
        } else { (old(stream).slots(),crate::prompt_gate::Decision::Wait) },
{
    stream.select(address)
}

pub struct Cut { pub before:nat, pub after:nat, pub updates:nat }

pub open spec fn follows(start:nat,cuts:Seq<Cut>)->bool decreases cuts.len() {
    if cuts.len()==0 { true } else {
        let p=cuts.drop_last();
        let c=cuts.last();
        follows(start,p) && c.before==(if p.len()>0 {p.last().after} else {start})
            && c.updates+c.after<=c.before
    }
}

pub open spec fn total(cuts:Seq<Cut>)->nat decreases cuts.len() {
    if cuts.len()==0 {0} else {total(cuts.drop_last())+cuts.last().updates}
}

pub proof fn run(start:nat,cuts:Seq<Cut>)
    requires start<=2*wire::MAX_FRAME, follows(start,cuts),
    ensures total(cuts)+(if cuts.len()>0 {cuts.last().after} else {start})<=start, total(cuts)<=100,
    decreases cuts.len(),
{
    if cuts.len()>0 { run(start,cuts.drop_last()); }
}

} // verus!
