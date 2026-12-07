//! One addressed parser attached to the installed request gate.
use crate::{controller, prompt_gate as gate, streaming_ingress as ingress, wire};
use vstd::prelude::*;

pub use crate::wire::Status;

verus! {

pub struct WireGate {
    address: u64,
    decoder: wire::Decoder,
    enrollment: ingress::Enrollment,
    open: bool,
}

impl WireGate {
    pub closed spec fn address(&self) -> u64 { self.address }
    pub closed spec fn live(&self) -> bool { self.open }
    pub closed spec fn input(&self) -> Seq<u8> { self.decoder.input() }
    pub closed spec fn slots(&self) -> Seq<gate::Gate> { self.enrollment.slots() }
    pub open spec fn parsed(&self) -> Status { wire::classify(self.address(),self.input()) }
    pub open spec fn current(&self) -> Status {
        if self.live() { self.parsed() } else { Status::Stopped }
    }
    pub closed spec fn valid(&self) -> bool {
        &&& self.decoder.valid()
        &&& self.address() == self.decoder.address()
        &&& self.address() == self.enrollment.address()
        &&& self.live() == self.enrollment.active()
        &&& self.slots().len() == 1
        &&& self.live() ==> match self.parsed() {
            Status::Pending => self.slots() == controller::fresh(),
            Status::Complete(bit) => self.slots() == seq![gate::Gate::Ready(bit)]
                || self.slots() == seq![gate::Gate::Decided],
            Status::Stopped => false,
        }
    }

    pub fn start(address: u64) -> (s: Self)
        ensures s.valid(), s.address() == address, s.live(), s.input().len() == 0,
            s.slots() == controller::fresh(), s.current() is Pending,
    {
        WireGate { address, decoder: wire::Decoder::start(address),
            enrollment: ingress::Enrollment::start(address), open: true }
    }

    pub fn status(&self) -> (s: Status)
        requires self.valid(),
        ensures s == self.current(),
    {
        if self.open { self.decoder.status() } else { Status::Stopped }
    }

    pub fn has_partial(&self) -> (partial: bool)
        requires self.valid(),
        ensures partial == (self.current() is Pending && self.input().len() > 0),
    {
        self.open && self.decoder.has_partial()
    }

    pub fn stop(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), !final(self).live(), final(self).address() == old(self).address(),
            final(self).input() == old(self).input(), final(self).slots() == old(self).slots(),
    {
        self.enrollment.stop();
        self.open = false;
    }

    pub fn eof(&mut self) -> (result: Status)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).address() == old(self).address(),
            final(self).input() == old(self).input(), final(self).slots() == old(self).slots(),
            final(self).live() == matches_complete(old(self).current()),
            result == final(self).current(),
    {
        match self.status() {
            Status::Complete(bit) => Status::Complete(bit),
            _ => { self.stop(); Status::Stopped },
        }
    }

    pub fn feed(&mut self, bytes: &[u8]) -> (result: Status)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).address() == old(self).address(),
            result == final(self).current(),
            ({
                if old(self).live() {
                    let after = wire::classify(old(self).address(),old(self).input()+bytes@);
                    &&& final(self).input() == old(self).input()+bytes@
                    &&& final(self).live() == !(after is Stopped)
                    &&& result == after
                    &&& final(self).slots() == receive_slots(old(self).slots(),old(self).parsed(),after)
                } else {
                    &&& !final(self).live()
                    &&& final(self).input() == old(self).input()
                    &&& final(self).slots() == old(self).slots()
                }
            }),
    {
        if !self.open {
            return Status::Stopped;
        }
        let ghost before = self.input();
        let ghost prior_slots = self.slots();
        let prior = self.decoder.status();
        let after = self.decoder.feed(bytes);
        match after {
            Status::Stopped => {
                // Invalid bytes retire the gate before another selection.
                self.enrollment.stop();
                self.open = false;
            },
            Status::Complete(bit) => {
                if matches!(prior,Status::Pending) {
                    assert(prior_slots == controller::fresh());
                    self.enrollment.consume(self.address,bit);
                    assert(self.slots() =~= seq![gate::Gate::Ready(bit)]);
                } else {
                    proof {
                        line_cannot_continue(self.address(),before,bytes@);
                        assert(prior == after);
                    }
                }
            },
            Status::Pending => {
                proof {
                    if matches_complete(wire::classify(self.address(),before)) {
                        line_cannot_continue(self.address(),before,bytes@);
                    }
                }
            },
        }
        after
    }

    pub fn select(&mut self, address: u64) -> (decision: gate::Decision)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).address() == old(self).address(),
            final(self).live() == old(self).live(), final(self).input() == old(self).input(),
            (final(self).slots(),decision) == if old(self).live() && address == old(self).address() {
                gate::act(old(self).slots(),gate::Stimulus::Select(0))
            } else { (old(self).slots(),gate::Decision::Wait) },
            decision matches gate::Decision::Request(session,bit) ==>
                old(self).live() && address == old(self).address()
                    && session == 0 && old(self).current() == Status::Complete(bit)
                    && old(self).input() == wire::line(address as nat,bit)
                    && final(self).slots() == seq![gate::Gate::Decided],
    {
        let ghost before = self.slots();
        let result = self.enrollment.select(address);
        proof {
            if self.live() && address == self.address() && before[0] is Ready {
                assert(self.slots() =~= seq![gate::Gate::Decided]);
            } else {
                assert(self.slots() == before);
            }
        }
        result
    }
}

pub open spec fn matches_complete(s: Status) -> bool { s is Complete }

pub open spec fn receive_slots(slots: Seq<gate::Gate>, before: Status, after: Status) -> Seq<gate::Gate> {
    match after {
        Status::Complete(bit) if before is Pending =>
            gate::act(slots,gate::Stimulus::Completed(gate::Notice { session: 0, accepted: bit })).0,
        _ => slots,
    }
}

proof fn line_cannot_continue(address: u64, before: Seq<u8>, more: Seq<u8>)
    requires matches_complete(wire::classify(address,before)),
    ensures
        more.len() == 0 ==> wire::classify(address,before+more) == wire::classify(address,before),
        more.len() > 0 ==> wire::classify(address,before+more) is Stopped,
{
    if more.len() == 0 {
        assert(before+more =~= before);
    } else {
        let yes = wire::line(address as nat,true);
        let no = wire::line(address as nat,false);
        let extra = before+more;
        let at = wire::header().len()+wire::decimal(address as nat).len()+12;
        assert(yes[at as int] == 116 && no[at as int] == 102);
        assert(at < yes.len() && at < no.len());
        assert(!wire::prefix(yes,extra)) by {
            if before == no {
                assert(extra[at as int] == no[at as int]);
            }
        }
        assert(!wire::prefix(no,extra)) by {
            if before == yes {
                assert(extra[at as int] == yes[at as int]);
            }
        }
    }
}

} // verus!
