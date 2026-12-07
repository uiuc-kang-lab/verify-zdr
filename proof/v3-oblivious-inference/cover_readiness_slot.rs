//! The cover owner receives an initialized readiness byte in every slot state.
use std::{io, mem, sync::Mutex};

pub(super) struct CoverSlot<T> {
    record: Option<T>,
    ready: u8,
}

impl<T> CoverSlot<T> {
    pub(super) fn empty() -> Self {
        Self { record: None, ready: 0 }
    }
}

#[inline(never)]
pub(super) fn publish<T>(slot: &Mutex<CoverSlot<T>>, response: T, qualified: bool, deadline: u64)
    -> io::Result<()>
{
    let mut state = slot.lock().map_err(|_| io::Error::other("checkpoint poisoned"))?;
    let timely = crate::public_notification::monotonic_ns()? < deadline;
    *state = CoverSlot { record: Some(response), ready: u8::from(qualified & timely) };
    Ok(())
}

pub(super) fn freeze<T>(slot: &Mutex<CoverSlot<T>>) -> io::Result<(Option<T>, u8)> {
    let mut state = slot.lock().map_err(|_| io::Error::other("checkpoint poisoned"))?;
    let frozen = mem::replace(&mut *state, CoverSlot::empty());
    Ok((frozen.record, frozen.ready))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn owner_byte_and_record_across_cutoff() {
        let slot = Mutex::new(CoverSlot::empty());
        assert_eq!(freeze(&slot).unwrap(), (None, 0));
        for qualified in [false, true] {
            for deadline in [0, u64::MAX] {
                publish(&slot, vec![7, 9], qualified, deadline).unwrap();
                assert_eq!(freeze(&slot).unwrap(), (Some(vec![7, 9]), u8::from(qualified && deadline > 0)));
                assert_eq!(freeze(&slot).unwrap(), (None, 0));
            }
        }
    }

    #[test]
    fn poisoned_publication_and_freeze_fail() {
        let slot = Mutex::new(CoverSlot::empty());
        std::thread::scope(|s| {
            assert!(s.spawn(|| {
                let _hold = slot.lock().unwrap();
                panic!("poison");
            }).join().is_err());
        });
        assert!(publish(&slot, (), false, u64::MAX).is_err());
        assert!(freeze(&slot).is_err());
    }
}
