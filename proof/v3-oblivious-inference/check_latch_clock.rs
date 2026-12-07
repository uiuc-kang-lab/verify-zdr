//! Hold the publisher after a real clock sample while it owns the actual latch.
use std::{cell::RefCell, io, os::unix::net::UnixDatagram, sync::mpsc, thread, time::Duration};
#[path="../../src/bin/client_checkpoint/dispatcher.rs"] mod dispatcher;
#[path="../../src/bin/client_checkpoint/timerfd.rs"] mod timerfd;

type Gate = (mpsc::Sender<u64>, mpsc::Receiver<()>);
thread_local! { static GATE: RefCell<Option<Gate>> = const { RefCell::new(None) }; }

fn monotonic_ns() -> io::Result<u64> {
    let mut t = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut t) } != 0 {
        return Err(io::Error::last_os_error());
    }
    let sample = t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64;
    if let Some((sampled, resume)) = GATE.with(|gate| gate.borrow_mut().take()) {
        sampled.send(sample).unwrap();
        resume.recv_timeout(Duration::from_secs(10)).map_err(io::Error::other)?;
    }
    Ok(sample)
}

fn run(bit: u8, probe_first: bool) -> io::Result<()> {
    let (tx, rx) = UnixDatagram::pair()?;
    rx.set_nonblocking(true)?;
    let cutoff = monotonic_ns()?;
    let target = cutoff + dispatcher::RELEASE_DELAY_NS;
    let (d, timer) = dispatcher::Dispatcher::new(cutoff)?;
    let mut guard_timer = timerfd::Armed::at(target)?;
    let (sampled, observe) = mpsc::channel();
    let (release, resume) = mpsc::channel();
    thread::scope(|scope| -> io::Result<()> {
        let publisher = scope.spawn(|| {
            GATE.with(|gate| *gate.borrow_mut() = Some((sampled, resume)));
            d.latch(bit)
        });
        let sample = observe.recv_timeout(Duration::from_secs(10)).map_err(io::Error::other)?;
        let mut timer = Some(timer);
        if sample >= target {
            release.send(()).unwrap();
            assert!(publisher.join().unwrap().is_err());
            return Err(io::Error::other("publisher missed the test setup window"));
        }
        let wait = guard_timer.wait();
        if wait.is_err() {
            release.send(()).unwrap();
            publisher.join().unwrap()?;
            return wait;
        }
        let attempted = if probe_first { Some(d.dispatch(timer.take().unwrap(), &tx)) } else { None };
        release.send(()).unwrap();
        publisher.join().unwrap()?;
        let mut bytes = [0u8; 2];
        if let Some(result) = attempted {
            assert!(result.is_err());
        } else {
            d.dispatch(timer.take().unwrap(), &tx)?;
            assert_eq!(rx.recv(&mut bytes)?, 1);
            assert_eq!(bytes[0], bit);
        }
        assert_eq!(rx.recv(&mut bytes).unwrap_err().kind(), io::ErrorKind::WouldBlock);
        Ok(())
    })
}

fn main() -> io::Result<()> {
    for bit in [0, 1] {
        run(bit, true)?;
        run(bit, false)?;
    }
    println!("both readiness values checked with the probe before and after latch publication");
    Ok(())
}
