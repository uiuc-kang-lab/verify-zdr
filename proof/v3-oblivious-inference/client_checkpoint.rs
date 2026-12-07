//! Trusted Linux client. One socket, public deadline and protected slot per request.
use std::{env, io, os::unix::net::UnixDatagram, sync::Mutex, thread};

fn monotonic_ns() -> io::Result<u64> {
    let mut time = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut time) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(time.tv_sec as u64 * 1_000_000_000 + time.tv_nsec as u64)
}

fn wait(deadline: u64) -> io::Result<()> {
    let time = libc::timespec {
        tv_sec: (deadline / 1_000_000_000) as libc::time_t,
        tv_nsec: (deadline % 1_000_000_000) as libc::c_long,
    };
    loop {
        let err = unsafe { libc::clock_nanosleep(libc::CLOCK_MONOTONIC,
            libc::TIMER_ABSTIME, &time, std::ptr::null_mut()) };
        if err == 0 { return Ok(()); }
        if err != libc::EINTR { return Err(io::Error::from_raw_os_error(err)); }
    }
}

pub fn request<T: Send>(receive: impl FnOnce() -> io::Result<T> + Send,
    qualifying: impl FnOnce(&T) -> bool + Send) -> io::Result<T>
{
    let deadline = env::var("V3_CHECKPOINT_MONOTONIC_NS").ok().and_then(|s| s.parse().ok())
        .ok_or_else(|| io::Error::other("missing public checkpoint"))?;
    let address = env::var_os("V3_CHECKPOINT_SOCKET")
        .ok_or_else(|| io::Error::other("missing checkpoint observer"))?;
    let observer = UnixDatagram::unbound()?;
    observer.connect(address)?;
    if monotonic_ns()? >= deadline { return Err(io::Error::other("checkpoint already passed")); }
    run(deadline, &observer, receive, qualifying)
}

fn run<T: Send>(deadline: u64, observer: &UnixDatagram,
    receive: impl FnOnce() -> io::Result<T> + Send,
    qualifying: impl FnOnce(&T) -> bool + Send) -> io::Result<T>
{
    let slot = Mutex::new(None);
    thread::scope(|scope| {
        let publish = &slot;
        let worker = thread::Builder::new().spawn_scoped(scope, move || -> io::Result<()> {
            let response = receive()?;
            if qualifying(&response) {
                let mut slot = publish.lock().map_err(|_| io::Error::other("checkpoint poisoned"))?;
                // The clock read inside the lock linearizes this protected commit.
                if monotonic_ns()? < deadline { *slot = Some(response); }
            }
            Ok(())
        })?;
        wait(deadline)?;
        let record = slot.lock().map_err(|_| io::Error::other("checkpoint poisoned"))?.take();
        if observer.send(&[u8::from(record.is_some())])? != 1 {
            return Err(io::Error::other("incomplete checkpoint disclosure"));
        }
        worker.join().map_err(|_| io::Error::other("request worker stopped"))??;
        record.ok_or_else(|| io::Error::other("no addressed record at checkpoint"))
    })
}
