//! One public callback for one epoch. Only a readiness byte crosses this latch.
use std::{io, os::{fd::AsRawFd, unix::net::UnixDatagram}, sync::Mutex};
use super::{monotonic_ns, timerfd::Armed};

pub(super) const RELEASE_DELAY_NS:u64 = 100_000_000;

pub(super) struct Dispatcher {
    target:u64,
    bit:Mutex<Option<u8>>,
}

impl Dispatcher {
    pub(super) fn new(cutoff:u64)->io::Result<(Self,Armed)> {
        let target=cutoff.checked_add(RELEASE_DELAY_NS)
            .ok_or_else(|| io::Error::other("release deadline overflow"))?;
        Ok((Self{target,bit:Mutex::new(None)},Armed::at(target)?))
    }

    // The protected coordinator calls once after freezing eligibility at cutoff.
    pub(super) fn latch(&self,bit:u8)->io::Result<()> {
        let mut slot=self.bit.lock().map_err(|_| io::Error::other("release latch poisoned"))?;
        if bit>1 || slot.is_some() || monotonic_ns()?>=self.target {
            return Err(io::Error::other("invalid or late release latch"));
        }
        *slot=Some(bit);
        Ok(())
    }

    // This is the only thread given the public sender. Never wait for private
    // preparation, queue capacity or another opportunity after this wake.
    #[inline(never)]
    pub(super) fn dispatch(&self,mut timer:Armed,observer:&UnixDatagram)->io::Result<()> {
        timer.wait()?;
        let bit=self.bit.try_lock().map_err(|_| io::Error::other("release latch unavailable"))?
            .ok_or_else(|| io::Error::other("empty release latch"))?;
        let sent=unsafe {libc::send(observer.as_raw_fd(), (&bit as *const u8).cast(),1,
                                     libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL)};
        if sent<0 {return Err(io::Error::last_os_error());}
        if sent!=1 {return Err(io::Error::other("incomplete public release"));}
        Ok(())
    }
}
