// Both targets are derived from the final request read. Completion of
// inference, the cancellation poll and reply encoding never move them.
use nix::sys::time::TimeSpec;
use nix::time::{clock_gettime, clock_nanosleep, ClockId, ClockNanosleepFlags};

struct Targets {
    poll: TimeSpec,
    response: TimeSpec,
}

#[derive(Default)]
pub struct PollDeadline(OnceCell<Targets>);

impl PollDeadline {
    fn arm(&self) -> io::Result<()> {
        let now = clock_gettime(ClockId::CLOCK_MONOTONIC)?;
        let poll = now.tv_sec().checked_add(DELAY_SECONDS)
            .ok_or_else(|| io::Error::other("poll deadline overflow"))?;
        let response = poll.checked_add(1)
            .ok_or_else(|| io::Error::other("response deadline overflow"))?;
        self.0.set(Targets {
            poll: TimeSpec::new(poll, now.tv_nsec()),
            response: TimeSpec::new(response, now.tv_nsec()),
        }).map_err(|_| io::Error::other("deadline already armed"))
    }

    pub fn wait(&self) -> io::Result<()> {
        let targets = self.0.get().ok_or_else(|| io::Error::other("deadline unavailable"))?;
        Self::wait_until(&targets.poll)
    }

    fn wait_response(&self) -> io::Result<()> {
        let targets = self.0.get().ok_or_else(|| io::Error::other("deadline unavailable"))?;
        Self::wait_until(&targets.response)
    }

    #[inline(never)]
    fn wait_until(target: &TimeSpec) -> io::Result<()> {
        loop {
            match clock_nanosleep(ClockId::CLOCK_MONOTONIC, ClockNanosleepFlags::TIMER_ABSTIME, target) {
                Ok(_) => return Ok(()),
                Err(nix::errno::Errno::EINTR) => continue,
                Err(error) => return Err(error.into()),
            }
        }
    }
}
