#[path="../../src/bin/public_notification/mod.rs"]
mod public_notification;

use public_notification::{dispatcher::{Dispatcher, start}, monotonic_ns, timerfd::Armed};
use std::{io, os::unix::net::UnixDatagram, thread};

fn exercise(bit: Option<u8>, full: bool) -> io::Result<()> {
    let (tx, rx) = UnixDatagram::pair()?;
    tx.set_nonblocking(true)?;
    rx.set_nonblocking(true)?;
    if full {
        loop {
            match tx.send(&[7]) {
                Ok(1) => {}
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                other => panic!("unexpected fill result {other:?}"),
            }
        }
    }
    let cutoff = monotonic_ns()? + 20_000_000;
    let (dispatcher, timer) = Dispatcher::new(cutoff)?;
    let mut checkpoint = Armed::at(cutoff)?;
    thread::scope(|scope| -> io::Result<()> {
        let child = start(scope, &dispatcher, timer, &tx)?;
        checkpoint.wait()?;
        if let Some(value) = bit {
            dispatcher.latch(value)?;
        }
        let result = child.join().unwrap();
        if full {
            assert_eq!(result.unwrap_err().kind(), io::ErrorKind::WouldBlock);
        } else {
            assert_eq!(result.is_ok(), bit.is_some());
        }
        Ok(())
    })?;
    let mut observed = None;
    let mut buf = [0; 2];
    loop {
        match rx.recv(&mut buf) {
            Ok(1) if full && buf[0] == 7 => {}
            Ok(1) => assert!(observed.replace(buf[0]).is_none()),
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
            other => panic!("unexpected receive result {other:?}"),
        }
    }
    assert_eq!(observed, if full { None } else { bit });
    Ok(())
}

fn main() -> io::Result<()> {
    for bit in [None, Some(0), Some(1)] {
        exercise(bit, false)?;
    }
    exercise(Some(1), true)
}
