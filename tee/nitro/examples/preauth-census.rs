//! One-shot, non-debug guest qualification of a freshly launched enrolled client.
// The common relay needs an absolute deadline while accepting its one client.
mod pipeline {
    use std::io;
    use std::os::fd::{AsRawFd, BorrowedFd};
    pub fn now() -> io::Result<i64> {
        let mut t = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut t) } < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(t.tv_sec * 1_000_000_000 + t.tv_nsec)
    }
    pub fn wait_readable(fd: BorrowedFd<'_>, deadline: i64) -> io::Result<()> {
        let mut p = libc::pollfd {
            fd: fd.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        loop {
            let left = (deadline - now()?).max(0);
            let t = libc::timespec {
                tv_sec: left / 1_000_000_000,
                tv_nsec: left % 1_000_000_000,
            };
            let n = unsafe { libc::ppoll(&mut p, 1, &t, std::ptr::null()) };
            if n == 1 && p.revents & libc::POLLIN != 0 {
                return Ok(());
            }
            if n == 0 {
                return Err(io::ErrorKind::TimedOut.into());
            }
            if n > 0 {
                return Err(io::ErrorKind::InvalidData.into());
            }
            let err = io::Error::last_os_error();
            if err.kind() != io::ErrorKind::Interrupted {
                return Err(err);
            }
        }
    }
}
#[path = "../src/bin/recipient_origin/relay.rs"]
mod relay;
#[allow(dead_code)]
#[path = "../src/verify.rs"]
mod selected_verifier;

use confined_boundary::{attestation_acceptance, attestation_document, attestation_parser};
use confined_nitro::{config, nsm::Nsm, recipient::service_offer_binding};
use confined_tee::channel::EvidenceProvider;
use sha2::{Digest, Sha256};
use std::io::{self, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::process::CommandExt;
use std::process::{Command, Stdio};
use std::time::Duration;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const INNER: usize = 4112;
const WRAPPED: usize = 13 + INNER;

fn status(inner: &[u8]) -> Result<u8> {
    if inner.len() != INNER
        || &inner[..4] != b"PCS1"
        || inner[4] > 7
        || inner[5] != 0
        || inner[12..16] != [0; 4]
    {
        return Err("invalid helper header".into());
    }
    let count = u16::from_be_bytes(inner[6..8].try_into()?) as usize;
    if count > 1024 || inner[16 + 4 * count..].iter().any(|&b| b != 0) {
        return Err("invalid census extent".into());
    }
    let mut targets = 0;
    for (i, row) in inner[16..16 + 4 * count].chunks_exact(4).enumerate() {
        if row[2] > 8 && row != [1, 1, 9, 0] {
            return Err("unknown descriptor class".into());
        }
        match row[3] {
            0 | 1 => (),
            2 if row[..3] == [0, 0, 1] && i + 1 == count => targets += 1,
            _ => return Err("invalid syscall entry/exit order".into()),
        }
    }
    if (inner[4] == 0) != (targets == 1) {
        return Err("inconsistent target status".into());
    }
    if inner[4] == 0 && (count < 2 || inner[16..20] != [1, 66, 8, 1] || inner[8..12] != [255; 4]) {
        return Err("missing completed pinned exec or unexpected failure".into());
    }
    Ok(inner[4])
}

fn binding(challenge: &[u8; 32], selector: u8, service: &[u8; 32], report: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"fv-zdr/preauth-census/v1\0");
    h.update(challenge);
    h.update([selector]);
    h.update(service);
    h.update((report.len() as u32).to_be_bytes());
    h.update(report);
    h.finalize().into()
}

fn case(selector: u8) -> Result<[u8; 65]> {
    match selector {
        0 => {
            let mut v = [b' '; 65];
            let prompt = b"What is 2 + 2?";
            v[0] = 64;
            v[1..1 + prompt.len()].copy_from_slice(prompt);
            Ok(v)
        }
        1 => {
            let mut v = [b'x'; 65];
            v[0] = 65;
            Ok(v)
        }
        _ => Err("invalid fixture selector".into()),
    }
}

fn untraced() -> [u8; INNER] {
    let mut b = [0; INNER];
    b[..4].copy_from_slice(b"PCS1");
    b[4] = 1;
    b[8..12].fill(0xff);
    b
}

fn census(selector: u8, addr: std::net::SocketAddr) -> Result<[u8; INNER]> {
    let (stdin, mut writer) = io::pipe()?;
    writer.write_all(&case(selector)?)?;
    drop(writer);
    let (_frame_reader, frame) = io::pipe()?;
    let fd = frame.as_raw_fd();
    if fd < 3 {
        return Err("frame descriptor overlaps standard descriptors".into());
    }
    let path = format!("/v3-census-notice-{}", std::process::id());
    let _notice = std::os::unix::net::UnixDatagram::bind(&path)?;
    let mut private: libc::cpu_set_t = unsafe { std::mem::zeroed() };
    if unsafe { libc::sched_getaffinity(0, size_of_val(&private), &mut private) } < 0 {
        return Err(io::Error::last_os_error().into());
    }
    if unsafe { libc::CPU_COUNT(&private) } < 2 {
        return Err("requires two guest CPUs".into());
    }
    let notification = (0..libc::CPU_SETSIZE as usize)
        .rev()
        .find(|&n| unsafe { libc::CPU_ISSET(n, &private) })
        .ok_or("empty CPU set")?;
    unsafe {
        libc::CPU_CLR(notification, &mut private);
    }
    let mut command = Command::new("/opt/v3/preauth-census");
    command
        .env_clear()
        .args(["/opt/v3/policy.json", &addr.to_string(), "2"])
        .env("V3_CHECKPOINT_SOCKET", &path)
        .env(
            "V3_CHECKPOINT_MONOTONIC_NS",
            (pipeline::now()? + 210_000_000_000i64).to_string(),
        )
        .env("V3_NOTIFICATION_CPU", notification.to_string())
        .env("V3_TRUSTED_CLIENT_ROLE", "genuine")
        .env("V3_PRIVATE_FRAME_FD", fd.to_string())
        .stdin(stdin)
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    unsafe {
        command.pre_exec(move || {
            if libc::fcntl(fd, libc::F_SETFD, 0) < 0
                || libc::sched_setaffinity(0, size_of_val(&private), &private) < 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut child = command.spawn()?;
    let mut out = [0; INNER];
    let result = (|| -> Result<()> {
        let mut stream = child
            .stdout
            .take()
            .ok_or("missing census report descriptor")?;
        stream.read_exact(&mut out)?;
        if stream.read(&mut [0])? != 0 {
            return Err("trailing helper bytes".into());
        }
        let code = status(&out)?;
        if child.wait()?.success() != (code == 0) {
            return Err("helper exit status mismatch".into());
        }
        Ok(())
    })();
    if result.is_err() {
        let _ = child.kill();
        let _ = child.wait();
    }
    std::fs::remove_file(&path)?;
    result?;
    Ok(out)
}

fn guest() -> Result<()> {
    let mut nsm = Nsm::open().map_err(|_| "NSM open failed")?;
    nsm.locked_boot_pcrs()
        .map_err(|_| "guest PCRs are not locked, measured and nonzero")?;
    let listener = vsock::VsockListener::bind_with_cid_port(libc::VMADDR_CID_ANY, 5122)?;
    let (mut host, _) = listener.accept()?;
    host.set_read_timeout(Some(Duration::from_secs(30)))?;
    host.set_write_timeout(Some(Duration::from_secs(30)))?;
    let mut challenge = [0; 32];
    let mut selector = [0; 1];
    host.read_exact(&mut challenge)?;
    host.read_exact(&mut selector)?;
    case(selector[0])?;
    let relay = relay::Relay::start()?;
    let inner = census(selector[0], relay.address()).unwrap_or_else(|_| untraced());
    let service = relay.finish();
    let class = match (status(&inner)?, service.is_ok()) {
        (0, true) => 0,
        (_, true) => 1,
        (_, false) => 2,
    };
    let mut report = Vec::with_capacity(WRAPPED);
    report.extend_from_slice(b"V3CR0001");
    report.push(class);
    report.extend_from_slice(&(INNER as u32).to_be_bytes());
    report.extend_from_slice(&inner);
    let evidence = nsm
        .evidence(binding(
            &challenge,
            selector[0],
            &service.unwrap_or([0; 32]),
            &report,
        ))
        .map_err(|_| "NSM signing failed")?;
    host.write_all(&(WRAPPED as u32).to_be_bytes())?;
    host.write_all(&report)?;
    host.write_all(&(evidence.len() as u32).to_be_bytes())?;
    host.write_all(&evidence)?;
    host.shutdown(std::net::Shutdown::Write)?;
    Ok(())
}

fn framed(input: &mut impl Read, max: usize) -> Result<Vec<u8>> {
    let mut n = [0; 4];
    input.read_exact(&mut n)?;
    let len = u32::from_be_bytes(n) as usize;
    if len == 0 || len > max {
        return Err("invalid frame length".into());
    }
    let mut b = vec![0; len];
    input.read_exact(&mut b)?;
    Ok(b)
}

fn verify(args: &[String]) -> Result<()> {
    if args.len() != 8 {
        return Err("expected PCR0 PCR1 PCR2 challenge selector timestamp service-challenge service-offer-file".into());
    }
    let pcrs = [
        config::hex(&args[0])?,
        config::hex(&args[1])?,
        config::hex(&args[2])?,
    ];
    if pcrs.contains(&[0; 48]) {
        return Err("debug measurement".into());
    }
    let challenge = config::hex(&args[3])?;
    let selector = match args[4].as_str() {
        "0" => 0,
        "1" => 1,
        _ => return Err("invalid selector".into()),
    };
    let mut input = io::stdin().lock();
    let report = framed(&mut input, WRAPPED)?;
    let doc = framed(&mut input, attestation_parser::MAX_DOCUMENT)?;
    if input.read(&mut [0])? != 0
        || report.len() != WRAPPED
        || &report[..8] != b"V3CR0001"
        || report[9..13] != (INNER as u32).to_be_bytes()
    {
        return Err("invalid signed report layout".into());
    }
    let inner = status(&report[13..])?;
    let name = match (report[8], inner) {
        (0, 0) => "complete",
        (1, 1..=7) => "incomplete",
        (2, _) => "incomplete-no-offer",
        _ => return Err("invalid receipt class".into()),
    };
    let digest = if report[8] == 2 {
        if args[6] != "-" || args[7] != "-" {
            return Err("unexpected service evidence".into());
        }
        [0; 32]
    } else {
        let mut bytes = Vec::new();
        std::fs::File::open(&args[7])?
            .take(65537)
            .read_to_end(&mut bytes)?;
        service_offer_binding(&config::hex(&args[6])?, &bytes)?
    };
    let accepted = attestation_acceptance::verify(
        &selected_verifier::NativeVerifier,
        include_bytes!("../aws-root.der"),
        &doc,
        args[5].parse()?,
    )
    .map_err(|_| "invalid AWS Nitro quote")?;
    let payload = attestation_parser::decode(&doc)
        .ok_or("invalid COSE document")?
        .payload;
    let claims = attestation_document::parse(payload).ok_or("invalid document claims")?;
    if claims.pcrs != pcrs
        || accepted.evidence().binding != &binding(&challenge, selector, &digest, &report)
    {
        return Err("wrong report, guest, service, selector or challenge".into());
    }
    let serde_cbor::Value::Map(fields) = serde_cbor::from_slice(payload)? else {
        return Err("invalid claims map".into());
    };
    let Some(serde_cbor::Value::Text(module)) =
        fields.get(&serde_cbor::Value::Text("module_id".into()))
    else {
        return Err("missing signed module epoch".into());
    };
    println!(
        "{}",
        serde_json::json!({"signed_module":module,"report_sha256":format!("{:x}",Sha256::digest(&report)),"status":name})
    );
    Ok(())
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let result = if args.is_empty() {
        guest()
    } else {
        verify(&args)
    };
    if let Err(error) = result {
        eprintln!("{error}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn complete_requires_exec_and_final_input_entry() {
        let mut r = untraced();
        assert_eq!(status(&r).unwrap(), 1);
        r[4] = 0;
        r[7] = 2;
        r[16..24].copy_from_slice(&[1, 66, 8, 1, 0, 0, 1, 2]);
        assert_eq!(status(&r).unwrap(), 0);
        for (offset, v) in [
            (4, 2),
            (7, 1),
            (8, 0),
            (17, 65),
            (19, 0),
            (22, 7),
            (23, 1),
            (24, 1),
        ] {
            let mut other = r;
            other[offset] = v;
            assert!(status(&other).is_err());
        }
    }
    #[test]
    fn missing_public_ssl_configuration_cannot_be_opened_or_read() {
        let mut r = untraced();
        r[7] = 1;
        r[16..20].copy_from_slice(&[1, 1, 9, 0]); // x86 openat, reviewed missing file
        assert_eq!(status(&r).unwrap(), 1);
        for (offset, value) in [(16, 0), (17, 0), (18, 10), (19, 1)] {
            let mut modified = r;
            modified[offset] = value;
            assert!(status(&modified).is_err());
        }
    }
    #[test]
    fn binding_commits_to_challenge_selector_service_and_report() {
        let c = [42; 32];
        let service = [19; 32];
        let r = untraced();
        let known = binding(&c, 0, &service, &r);
        for candidate in [
            binding(&[0; 32], 0, &service, &r),
            binding(&c, 1, &service, &r),
            binding(&c, 0, &[0; 32], &r),
            binding(&c, 0, &service, &r[..INNER - 1]),
        ] {
            assert_ne!(candidate, known);
        }
    }
}
