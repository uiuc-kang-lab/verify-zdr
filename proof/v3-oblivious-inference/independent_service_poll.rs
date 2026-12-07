// The final positive request read starts two independent absolute waits. The
// response path and cancellation callback each consume their own wait result.
use nix::errno::Errno;
use nix::poll::{poll, PollFd, PollFlags, PollTimeout};
use nix::sys::socket::{shutdown, Shutdown};
use nix::sys::time::TimeSpec;
use nix::time::{clock_gettime, clock_nanosleep, ClockId, ClockNanosleepFlags};
use std::os::fd::{AsFd, AsRawFd, OwnedFd};
use std::sync::{Arc, Mutex, OnceLock};
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::{Builder, JoinHandle};

struct Waiter<T> {
    thread: Mutex<Option<JoinHandle<nix::Result<T>>>>,
    result: OnceLock<nix::Result<T>>,
}

impl<T: Copy + Send + 'static> Waiter<T> {
    fn start(run: impl FnOnce() -> nix::Result<T> + Send + 'static) -> io::Result<Self> {
        let thread = Builder::new().spawn(run)?;
        Ok(Self { thread: Mutex::new(Some(thread)), result: OnceLock::new() })
    }

    fn get(&self) -> io::Result<T> {
        let result = self.result.get_or_init(|| {
            let thread = self.thread.lock().map_err(|_| Errno::EIO)?.take().ok_or(Errno::EIO)?;
            thread.join().unwrap_or(Err(Errno::EIO))
        });
        (*result).map_err(io::Error::from)
    }
}

impl<T> Drop for Waiter<T> {
    fn drop(&mut self) {
        // An early error or unused cancellation callback must not detach a
        // task holding this epoch's socket, including a partial arm failure.
        if let Some(thread) = self.thread.get_mut().unwrap_or_else(|e| e.into_inner()).take() {
            let _ = thread.join();
        }
    }
}

struct Armed {
    response_target: TimeSpec,
    cancellation: Waiter<bool>,
    publication: Waiter<()>,
}

pub struct PollDeadline {
    socket: Arc<OwnedFd>,
    started: AtomicBool,
    armed: OnceLock<Armed>,
}

impl PollDeadline {
    pub fn new(socket: OwnedFd) -> Self {
        Self { socket: Arc::new(socket), started: AtomicBool::new(false), armed: OnceLock::new() }
    }

    fn arm(&self) -> io::Result<()> {
        if self.started.swap(true, Ordering::Relaxed) {
            return Err(io::Error::other("deadline already armed"));
        }
        let now = clock_gettime(ClockId::CLOCK_MONOTONIC)?;
        let poll_sec = now.tv_sec().checked_add(DELAY_SECONDS)
            .ok_or_else(|| io::Error::other("poll deadline overflow"))?;
        let response_sec = poll_sec.checked_add(1)
            .ok_or_else(|| io::Error::other("response deadline overflow"))?;
        let poll_target = TimeSpec::new(poll_sec, now.tv_nsec());
        let response_target = TimeSpec::new(response_sec, now.tv_nsec());
        let socket = Arc::clone(&self.socket);
        let cancellation = Waiter::start(move || {
            Self::wait_until(&poll_target)?;
            // nix has no named Linux POLLRDHUP flag. Preserve the raw request
            // bit. With exactly one fd, Linux reports an event only for that
            // bit or an unconditional POLLHUP, POLLERR or POLLNVAL.
            let mask = PollFlags::from_bits_retain(libc::POLLRDHUP);
            let mut fds = [PollFd::new(socket.as_fd(), mask)];
            Ok(!matches!(poll(&mut fds, PollTimeout::ZERO), Ok(0)))
        })?;
        let publication = Waiter::start(move || Self::wait_until(&response_target))?;
        self.armed.set(Armed { response_target, cancellation, publication })
            .map_err(|_| io::Error::other("deadline already armed"))
    }

    fn targets(&self) -> io::Result<&Armed> {
        self.armed.get().ok_or_else(|| io::Error::other("deadline unavailable"))
    }

    pub fn cancelled(&self) -> bool {
        self.targets().and_then(|state| state.cancellation.get()).unwrap_or(true)
    }

    pub fn before_response(&self) -> io::Result<bool> {
        let target = self.targets()?.response_target;
        let now = clock_gettime(ClockId::CLOCK_MONOTONIC)?;
        Ok((now.tv_sec(), now.tv_nsec()) < (target.tv_sec(), target.tv_nsec()))
    }

    pub fn wait_response(&self) -> io::Result<()> {
        self.targets()?.publication.get()
    }

    pub fn finish_transport(&self) -> io::Result<()> {
        // Called by the protocol owner after its final receipt attempt.
        match shutdown(self.socket.as_raw_fd(), Shutdown::Both) {
            Ok(()) | Err(Errno::ENOTCONN) => Ok(()),
            Err(error) => Err(error.into()),
        }
    }

    #[inline(never)]
    fn wait_until(target: &TimeSpec) -> nix::Result<()> {
        loop {
            match clock_nanosleep(ClockId::CLOCK_MONOTONIC, ClockNanosleepFlags::TIMER_ABSTIME, target) {
                Ok(_) => return Ok(()),
                Err(Errno::EINTR) => continue,
                Err(error) => return Err(error),
            }
        }
    }
}
