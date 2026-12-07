//! Trusted client. Randomize only the notification target. Eligibility retains
//! the original deadline even when taking the slot or acquiring entropy is late.
use std::io::{self, Read};

#[inline(never)]
fn target(deadline: u64, draw: u32) -> Option<u64> {
    deadline.checked_add(u64::from(draw & ((1 << 27) - 1)))
}

pub(super) fn wait(deadline: u64) -> io::Result<()> {
    let mut bytes = [0; 4];
    std::fs::File::open("/dev/urandom")?.read_exact(&mut bytes)?;
    let at = target(deadline, u32::from_le_bytes(bytes))
        .ok_or_else(|| io::Error::other("checkpoint notification time overflow"))?;
    super::wait(at)
}
