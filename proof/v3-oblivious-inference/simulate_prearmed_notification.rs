//! Physical simulator for an enrolled epoch, from the public deadline and
//! the single bit supplied by the ideal functionality after expiration.
#[path = "../src/bin/client_checkpoint/delay.rs"]
mod delay;
#[path = "../src/bin/client_checkpoint/timerfd.rs"]
mod timerfd;

use std::{env, fs::File, io::{self, Read}, os::{fd::AsFd, unix::net::UnixDatagram}};

fn main() -> io::Result<()> {
    let mut args = env::args_os().skip(1);
    let deadline = args.next().and_then(|arg| arg.to_str()?.parse::<u64>().ok())
        .filter(|&deadline| deadline != 0)
        .ok_or_else(|| io::Error::other("expected a positive absolute monotonic cutoff"))?;
    let destination = args.next().ok_or_else(|| io::Error::other("missing observer socket"))?;
    if args.next().is_some() { return Err(io::Error::other("unexpected arguments")); }
    let observer = UnixDatagram::unbound()?;
    observer.connect(destination)?;
    let mut timer = timerfd::Armed::new(deadline)?;
    timer.wait()?;
    // Reading only here prevents the leaked bit from choosing the timer target.
    let mut bit = [0];
    let channel = io::stdin().as_fd().try_clone_to_owned()?;
    File::from(channel).read_exact(&mut bit)?;
    if bit[0]>1 { return Err(io::Error::other("invalid readiness bit")); }
    if observer.send(&bit)? != 1 { return Err(io::Error::other("incomplete notification")); }
    Ok(())
}
