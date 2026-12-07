//! Run only on the private caller's device. The TCP relay receives Noise frames.
#[allow(dead_code)]
mod private_ingress;
use confined_nitro::{config::hex, protocol};
use confined_tee::channel::ResponseStatus;
use std::io::{self, Read};
use std::net::TcpStream;
use std::time::Duration;
use zeroize::Zeroizing;

fn run() -> io::Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [relay, executable, pcr0, pcr1, pcr2] = args.as_slice() else {
        return Err(io::Error::other("expected relay address, origin SHA256, PCR0, PCR1, PCR2"));
    };
    let parse = io::Error::other;
    let policy = private_ingress::policy(hex(executable).map_err(parse)?, [
        hex(pcr0).map_err(parse)?, hex(pcr1).map_err(parse)?, hex(pcr2).map_err(parse)?,
    ])?;
    let mut stream = TcpStream::connect(relay)?;
    stream.set_read_timeout(Some(Duration::from_secs(600)))?;
    stream.set_write_timeout(Some(Duration::from_secs(600)))?;
    let session = protocol::connect_nitro(&mut stream, &policy, Box::new(snow::resolvers::DefaultResolver))?;
    let mut input = Zeroizing::new([0u8; private_ingress::WIDTH]);
    let mut stdin = io::stdin().lock();
    stdin.read_exact(input.as_mut())?;
    if stdin.read(&mut [0u8; 1])? != 0 {
        return Err(io::Error::other("expected exactly 65 input bytes"));
    }
    let receipt = protocol::request(&mut stream, session, input.as_ref())?;
    if receipt.status() != ResponseStatus::Complete || receipt.body() != [1] {
        return Err(io::Error::other("origin did not confirm delivery"));
    }
    Ok(())
}

fn main() -> io::Result<()> { run() }
