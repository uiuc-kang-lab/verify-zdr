//! One protected timestamp and one stored result for each completed receive.
use std::{io, sync::Mutex};

#[inline(never)]
pub(super) fn publish<T>(
    slot: &Mutex<Option<(T, bool)>>,
    response: T,
    qualified: bool,
    deadline: u64,
) -> io::Result<()> {
    let attempt = (|| {
        let mut slot = slot.lock().map_err(|_| io::Error::other("checkpoint poisoned"))?;
        let before_deadline = super::public_notification::monotonic_ns()? < deadline;
        *slot = Some((response, qualified & before_deadline));
        Ok(())
    })();
    // An ineligible response cannot turn an otherwise successful worker into
    // a clock or publication error. A qualifying response propagates the error.
    match attempt {
        Err(_) if !qualified => Ok(()),
        result => result,
    }
}
