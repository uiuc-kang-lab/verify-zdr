//! Deliver a typed V2 prompt notice only on the enrolled parser's first completion.
use crate::{prompt_gate as gate, wire::{self,Status}, wire_gate::WireGate, wire_identity};
use vstd::prelude::*;

verus! {

pub open spec fn pending(s:Status) -> nat { if s is Pending {1} else {0} }
pub open spec fn count(v:Option<gate::Notice>) -> nat { if v.is_some() {1} else {0} }

proof fn extension(address:u64, value:bool, bytes:Seq<u8>, more:Seq<u8>)
    requires bytes==wire::line(address as nat,value),
    ensures !(wire::classify(address,bytes+more) is Pending),
{
    let all=bytes+more;
    if wire::classify(address,all) is Pending {
        let bit=wire::prefix(wire::line(address as nat,true),all);
        let pattern=wire::line(address as nat,bit);
        assert(wire::prefix(pattern,all));
        assert forall|j:int| 0<=j<bytes.len() implies #[trigger] bytes[j]==pattern[j] by {
            assert(all[j]==bytes[j]);
        }
        wire_identity::complete_prefix_identity(address,bit,address,value);
        assert(all.len()==bytes.len());
        assert(all =~= bytes);
    }
}

proof fn stopped_extension(address:u64, bytes:Seq<u8>, more:Seq<u8>)
    requires wire::classify(address,bytes) is Stopped,
    ensures !(wire::classify(address,bytes+more) is Pending),
{
    let all=bytes+more;
    if wire::classify(address,all) is Pending {
        let bit=wire::prefix(wire::line(address as nat,true),all);
        let pattern=wire::line(address as nat,bit);
        assert(wire::prefix(pattern,all));
        assert forall|j:int| 0<=j<bytes.len() implies #[trigger] bytes[j]==pattern[j] by {
            assert(all[j]==bytes[j]);
        }
        assert(wire::prefix(pattern,bytes));
    }
}

pub fn feed(stream:&mut WireGate,bytes:&[u8]) -> (out:(Status,Option<gate::Notice>))
    requires old(stream).valid(),
    ensures final(stream).valid(), final(stream).address()==old(stream).address(),
        out.0==final(stream).current(),
        final(stream).current()==if old(stream).live() {
            wire::classify(old(stream).address(),old(stream).input()+bytes@)
        } else { Status::Stopped },
        out.1==match (old(stream).current(),out.0) {
            (Status::Pending,Status::Complete(bit))=>Some(gate::Notice{session:0,accepted:bit}),
            _=>None,
        },
        out.1 matches Some(n) ==> final(stream).input()==wire::line(old(stream).address() as nat,n.accepted),
        pending(final(stream).current())+count(out.1)<=pending(old(stream).current()),
{
    let before=stream.status();
    let ghost prior=stream.input();
    let ghost live=stream.live();
    let after=stream.feed(bytes);
    proof {
        if let Status::Complete(bit)=before {
            extension(stream.address(),bit,prior,bytes@);
        } else if before is Stopped && live {
            stopped_extension(stream.address(),prior,bytes@);
        }
    }
    let event=match after {
        Status::Complete(bit) if matches!(before,Status::Pending)=>Some(gate::Notice{session:0,accepted:bit}),
        _=>None,
    };
    (after,event)
}

// EOF, retirement and stock selections can be interleaved with deliveries.
pub fn eof(stream:&mut WireGate) -> (out:Status)
    requires old(stream).valid(),
    ensures final(stream).valid(), out==final(stream).current(),
        pending(final(stream).current())<=pending(old(stream).current()),
        final(stream).input()==old(stream).input(), final(stream).slots()==old(stream).slots(),
{
    stream.eof()
}

pub fn stop(stream:&mut WireGate)
    requires old(stream).valid(),
    ensures final(stream).valid(), final(stream).current() is Stopped,
        pending(final(stream).current())==0,
{
    stream.stop();
}

pub fn select(stream:&mut WireGate, address:u64) -> (out:gate::Decision)
    requires old(stream).valid(),
    ensures final(stream).valid(), final(stream).current()==old(stream).current(),
        (final(stream).slots(),out)==if old(stream).live() && address==old(stream).address() {
            gate::act(old(stream).slots(),gate::Stimulus::Select(0))
        } else { (old(stream).slots(),gate::Decision::Wait) },
{
    stream.select(address)
}

pub struct Change { pub before:Status, pub after:Status, pub notice:Option<gate::Notice> }

pub open spec fn total(rows:Seq<Change>) -> nat decreases rows.len() {
    if rows.len()==0 { 0 } else { total(rows.drop_last())+count(rows.last().notice) }
}

pub open spec fn follows(rows:Seq<Change>, initial:Status) -> bool decreases rows.len() {
    if rows.len()==0 { true } else {
        let r=rows.last();
        let prefix=rows.drop_last();
        &&& follows(prefix,initial)
        &&& r.before==if prefix.len()>0 { prefix.last().after } else { initial }
        &&& pending(r.after)+count(r.notice)<=pending(r.before)
    }
}

pub proof fn enrolled_run(rows:Seq<Change>,initial:Status)
    requires follows(rows,initial),
    ensures total(rows)+pending(if rows.len()>0 {rows.last().after} else {initial})<=pending(initial),
        total(rows)<=1,
    decreases rows.len(),
{
    if rows.len()>0 { enrolled_run(rows.drop_last(),initial); }
}

} // verus!
