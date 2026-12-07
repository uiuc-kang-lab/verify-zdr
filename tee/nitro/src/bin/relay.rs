//! Untrusted parent: opaque byte copying only. One TCP connection, no persistence.
#[cfg(target_os = "linux")]
fn run() -> Result<(), Box<dyn std::error::Error>> {
    use std::{
        io,
        net::{Shutdown, TcpListener},
        thread,
    };
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        return Err("usage: nitro-relay LISTEN_ADDR ENCLAVE_CID".into());
    }
    let listener = TcpListener::bind(&args[1])?;
    let (mut tcp, _) = listener.accept()?;
    drop(listener);
    let cid = args[2].parse()?;
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(120);
    let mut vsock = loop {
        match vsock::VsockStream::connect_with_cid_port(cid, confined_nitro::config::PORT) {
            Ok(stream) => break stream,
            Err(e) if std::time::Instant::now() >= deadline => return Err(e.into()),
            Err(_) => std::thread::sleep(std::time::Duration::from_millis(250)),
        }
    };
    let mut tcp_read = tcp.try_clone()?;
    let mut vsock_write = vsock.try_clone()?;
    let upstream = thread::spawn(move || {
        let result = io::copy(&mut tcp_read, &mut vsock_write);
        let _ = vsock_write.shutdown(Shutdown::Write);
        result
    });
    let result = io::copy(&mut vsock, &mut tcp);
    let _ = tcp.shutdown(Shutdown::Both);
    let _ = vsock.shutdown(Shutdown::Both);
    upstream.join().map_err(|_| "relay worker failed")??;
    result?;
    Ok(())
}
fn main() {
    #[cfg(target_os = "linux")]
    {
        if run().is_err() {
            eprintln!("nitro-relay: connection failed");
            std::process::exit(1);
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        eprintln!("Nitro relay requires Linux AF_VSOCK");
        std::process::exit(1);
    }
}
