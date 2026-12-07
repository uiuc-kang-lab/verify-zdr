//! One reserved inference on the trusted input owner's Linux machine.
//! Stdin is a private connected Unix datagram socket provided by the owner.
#[cfg(target_os = "linux")]
fn run() -> Result<(), Box<dyn std::error::Error>> {
    use confined_inference::{decoder::Decoder, qwen3, v3_prompt, v3_wire};
    use std::{fs, io, os::fd::AsFd, os::unix::net::UnixDatagram};

    let path = std::env::args_os().nth(1).ok_or("missing weights")?;
    let port = UnixDatagram::from(io::stdin().as_fd().try_clone_to_owned()?);
    let weights = fs::read(path)?;
    let capacity = v3_prompt::PREFILL_SLOTS + 2;
    let plan = qwen3::workspace_plan(capacity, 2, usize::MAX).ok_or("invalid workspace")?;
    let mut cache = vec![0; plan.cache_words];
    let mut logits = vec![0.0; qwen3::VOCAB];
    let mut decoder = Decoder::from_bf16_bytes(&weights, &mut cache, capacity)
        .map_err(|e| format!("{e:?}"))?;

    unsafe extern "C" { fn mlockall(flags: i32) -> i32; }
    if unsafe { mlockall(1) } != 0 {
        return Err(io::Error::last_os_error().into());
    }
    if port.send(b"R")? != 1 {
        return Err("incomplete startup".into());
    }

    // The extra byte distinguishes an oversized datagram, including one that
    // the kernel truncates. Multiple short datagrams cannot form one request.
    let mut request = [0; v3_wire::REQUEST_BYTES + 1];
    let size = loop {
        match port.recv(&mut request) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            result => break result,
        }
    };
    if matches!(size, Ok(v3_wire::REQUEST_BYTES)) {
        let mut record = [0; v3_wire::RESPONSE_BYTES];
        let body: &[u8; v3_wire::REQUEST_BYTES] =
            (&request[..v3_wire::REQUEST_BYTES]).try_into().unwrap();
        v3_wire::evaluate(&mut decoder, &mut logits, body, &mut record, &mut || false);
        // One attempt. The owner can withhold delivery if no record arrived.
        let _ = port.send(&record);
    }
    // Keep resources reserved until the owner's public retirement command,
    // including after a transport failure or an invalid datagram width.
    loop { std::thread::park(); }
}

fn main() {
    #[cfg(target_os = "linux")]
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
    #[cfg(not(target_os = "linux"))]
    panic!("the mailbox worker requires Linux");
}
