//! Bind an addressed notice from one trusted ingress to the enrolled stock slot.
use crate::{controller, prompt_gate as gate, prompt_history as history};
use vstd::prelude::*;

verus! {

pub struct Enrollment {
    address: u64,
    active: bool,
    controller: controller::Controller,
}

impl Enrollment {
    pub closed spec fn address(&self) -> u64 { self.address }
    pub closed spec fn active(&self) -> bool { self.active }
    pub closed spec fn slots(&self) -> Seq<gate::Gate> { self.controller.slots() }

    pub fn start(address: u64) -> (s: Self)
        ensures s.address() == address, s.active(), s.slots() == controller::fresh(),
    {
        Enrollment { address, active: true, controller: controller::Controller::start() }
    }

    // The trusted caller supplies fields of a consumed PromptNotice. Pipe
    // identity and epoch custody come from its original enrollment.
    pub fn consume(&mut self, notice_address: u64, accepted: bool)
        ensures
            final(self).address() == old(self).address(),
            final(self).active() == old(self).active(),
            final(self).slots() == if old(self).active() && notice_address == old(self).address() {
                gate::act(old(self).slots(), gate::Stimulus::Completed(
                    gate::Notice { session: 0, accepted })).0
            } else { old(self).slots() },
    {
        if self.active && notice_address == self.address {
            self.controller.feed(&history::Row::<()>::Seen(history::Public::Prompt(
                gate::Notice { session: 0, accepted })));
        }
    }

    // Called only for the controller's own selection on the stock route.
    pub fn select(&mut self, selected_address: u64) -> (decision: gate::Decision)
        ensures
            final(self).address() == old(self).address(),
            final(self).active() == old(self).active(),
            (final(self).slots(), decision) == if old(self).active() && selected_address == old(self).address() {
                gate::act(old(self).slots(), gate::Stimulus::Select(0))
            } else { (old(self).slots(), gate::Decision::Wait) },
    {
        if self.active && selected_address == self.address {
            self.controller.feed(&history::Row::<()>::OwnSelect(0))
        } else {
            gate::Decision::Wait
        }
    }

    pub fn stop(&mut self)
        ensures !final(self).active(), final(self).address() == old(self).address(),
            final(self).slots() == old(self).slots(),
    {
        self.active = false;
    }
}

} // verus!
