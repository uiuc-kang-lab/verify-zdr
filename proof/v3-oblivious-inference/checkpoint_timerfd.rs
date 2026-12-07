//! One absolute CLOCK_MONOTONIC timer, armed before the protected request worker starts.
use std::{fs::File, io::{self, Read}, os::fd::{AsRawFd, FromRawFd}};

pub(super) struct Armed(File);

impl Armed {
    #[inline(never)]
    pub(super) fn new(deadline: u64) -> io::Result<Self> {
        let target = super::delay::draw_target(deadline)?;
        let fd = unsafe { libc::timerfd_create(libc::CLOCK_MONOTONIC, libc::TFD_CLOEXEC) };
        if fd < 0 { return Err(io::Error::last_os_error()); }
        // timerfd_create returned a fresh descriptor. File owns it on every path.
        let file = unsafe { File::from_raw_fd(fd) };
        let spec = libc::itimerspec {
            it_interval: libc::timespec { tv_sec: 0, tv_nsec: 0 },
            it_value: libc::timespec {
                tv_sec: (target / 1_000_000_000) as libc::time_t,
                tv_nsec: (target % 1_000_000_000) as libc::c_long,
            },
        };
        if unsafe { libc::timerfd_settime(file.as_raw_fd(), libc::TFD_TIMER_ABSTIME,
                                          &spec, std::ptr::null_mut()) } != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(Self(file))
    }

    #[inline(never)]
    pub(super) fn wait(&mut self) -> io::Result<()> {
        let mut bytes = [0u8; 8];
        self.0.read_exact(&mut bytes)?;
        if u64::from_ne_bytes(bytes) != 1 {
            return Err(io::Error::other("unexpected checkpoint expiration count"));
        }
        Ok(())
    }
}
