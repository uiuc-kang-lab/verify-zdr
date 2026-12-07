//! Trusted Linux V3 client. Use one absolute release instant per authenticated request.
use std::io;

pub struct RequestRelease(libc::timespec);

impl RequestRelease {
    pub fn after_authentication() -> io::Result<Self> {
        let mut time = libc::timespec { tv_sec: 0, tv_nsec: 0 };
        // CLOCK_MONOTONIC supplies a normalized timespec on success.
        if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut time) } != 0 {
            return Err(io::Error::last_os_error());
        }
        time.tv_sec = time.tv_sec.checked_add(1)
            .ok_or_else(|| io::Error::other("release instant overflow"))?;
        Ok(Self(time))
    }

    #[inline(never)]
    pub fn wait(&self) -> io::Result<()> {
        loop {
            // The kernel ignores the remaining-time pointer for an absolute sleep.
            let error = unsafe { libc::clock_nanosleep(
                libc::CLOCK_MONOTONIC, libc::TIMER_ABSTIME, &self.0, std::ptr::null_mut(),
            ) };
            match error {
                0 => return Ok(()),
                libc::EINTR => continue,
                code => return Err(io::Error::from_raw_os_error(code)),
            }
        }
    }
}
