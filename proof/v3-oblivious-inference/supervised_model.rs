//! One protected evaluator and one socket owner for an authenticated session.
use super::{Completion, Handler, PollDeadline};
use confined_inference::v3_wire::{REQUEST_BYTES, RESPONSE_BYTES};
use std::io;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::mpsc::{sync_channel, SyncSender};
use zeroize::Zeroizing;

// A miss sends a full authenticated transport body with a reserved zero tag.
// Legitimate V3A1/count-zero private failures keep their original qualification.
struct Slot {
    bytes: [AtomicU8; RESPONSE_BYTES],
    eligible: AtomicBool,
}

impl Slot {
    fn new() -> Self {
        Self { bytes: std::array::from_fn(|_| AtomicU8::new(0)), eligible: AtomicBool::new(false) }
    }

    // The single writer installs *all* bytes before checking the clock. If
    // the release store is delayed beyond sampling, the receiver may miss.
    fn install(&self, record: &[u8; RESPONSE_BYTES], timely: impl FnOnce() -> bool) {
        for (cell, byte) in self.bytes.iter().zip(record) {
            cell.store(*byte, Ordering::Relaxed);
        }
        self.eligible.store(timely(), Ordering::Release);
    }

    fn sample(&self, output: &mut [u8]) {
        let mask = std::hint::black_box(0u8.wrapping_sub(self.eligible.load(Ordering::Acquire) as u8));
        for (out, cell) in output.iter_mut().zip(&self.bytes) {
            *out = mask & cell.load(Ordering::Relaxed);
        }
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        for cell in &mut self.bytes { zeroize::Zeroize::zeroize(cell.get_mut()); }
    }
}

type Request = Zeroizing<[u8; REQUEST_BYTES]>;

pub(super) struct AtCutoff<'a> {
    job: SyncSender<Request>,
    deadline: &'a PollDeadline,
    slot: &'a Slot,
}

impl Handler for AtCutoff<'_> {
    fn invoke(&mut self, request: &[u8], output: &mut [u8]) -> Completion {
        if request.len() != REQUEST_BYTES || output.len() != RESPONSE_BYTES {
            output.fill(0);
            return Completion::Rejected;
        }
        let mut owned = Zeroizing::new([0; REQUEST_BYTES]);
        owned.copy_from_slice(request);
        // Capacity one, one issued invocation. Even a failed evaluator leaves
        // the normal scheduled, authenticated zero-tag miss available.
        let _ = self.job.try_send(owned);
        if self.deadline.wait_response().is_err() {
            output.fill(0);
            return Completion::Failed;
        }
        self.slot.sample(output);
        Completion::Complete(RESPONSE_BYTES)
    }
}

pub(super) fn exchange(
    producer: &mut (impl Handler + Send),
    deadline: &PollDeadline,
    establish_fp: fn() -> bool,
    serve: impl FnOnce(&mut AtCutoff<'_>) -> io::Result<()>,
) -> io::Result<()> {
    let slot = Slot::new();
    let (job, incoming) = sync_channel::<Request>(1);
    std::thread::scope(|scope| {
        let shared = &slot;
        let worker = std::thread::Builder::new().spawn_scoped(scope, move || {
            let Ok(request) = incoming.recv() else { return };
            if !establish_fp() { return; }
            let mut record = Zeroizing::new([0; RESPONSE_BYTES]);
            if producer.invoke(request.as_slice(), record.as_mut_slice()) == Completion::Complete(RESPONSE_BYTES) {
                shared.install(&record, || deadline.before_response().unwrap_or(false));
            }
        })?;
        let mut handler = AtCutoff { job, deadline, slot: &slot };
        let result = serve(&mut handler);
        // Authentication or framing may have rejected the request without
        // invoking the handler. End the socket exchange before private cleanup.
        drop(handler);
        let closed = deadline.finish_transport();
        worker.join().map_err(|_| io::Error::other("private evaluator stopped"))?;
        result.and(closed)
    })
}
