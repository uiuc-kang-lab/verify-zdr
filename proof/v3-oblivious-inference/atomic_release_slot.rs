//! Shared only by the cutoff coordinator and the one-shot public dispatcher.
use std::sync::atomic::{AtomicU8, Ordering};

const EMPTY: u8 = 2;
const CLOSED: u8 = 3;

pub(super) struct ReleaseSlot(AtomicU8);

impl ReleaseSlot {
    pub(super) fn new() -> Self {
        Self(AtomicU8::new(EMPTY))
    }

    pub(super) fn publish(&self, bit: u8) -> bool {
        bit <= 1 && self.0.compare_exchange(EMPTY, bit, Ordering::Release, Ordering::Relaxed).is_ok()
    }

    pub(super) fn take(&self) -> Option<u8> {
        let previous = self.0.swap(CLOSED, Ordering::AcqRel);
        (previous <= 1).then_some(previous)
    }
}
