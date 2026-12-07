// Both the cancellation poll and the response gate use this session's
// single guest-monotonic timestamp, including after signal interruptions.
use nix::sys::time::TimeSpec;
use nix::time::{clock_gettime, clock_nanosleep, ClockId, ClockNanosleepFlags};

#[derive(Default)]
pub struct PollDeadline(OnceCell<TimeSpec>);

impl PollDeadline {
    fn arm(&self) -> io::Result<()> {
        let now = clock_gettime(ClockId::CLOCK_MONOTONIC)?;
        let seconds = now.tv_sec().checked_add(DELAY_SECONDS)
            .ok_or_else(|| io::Error::other("response deadline overflow"))?;
        let target = TimeSpec::new(seconds, now.tv_nsec());
        self.0.set(target).map_err(|_| io::Error::other("deadline already armed"))
    }

    #[inline(never)]
    pub fn wait(&self) -> io::Result<()> {
        let target = self.0.get().ok_or_else(|| io::Error::other("deadline unavailable"))?;
        loop {
            match clock_nanosleep(ClockId::CLOCK_MONOTONIC, ClockNanosleepFlags::TIMER_ABSTIME, target) {
                Ok(_) => return Ok(()),
                Err(nix::errno::Errno::EINTR) => continue,
                Err(error) => return Err(error.into()),
            }
        }
    }
}
