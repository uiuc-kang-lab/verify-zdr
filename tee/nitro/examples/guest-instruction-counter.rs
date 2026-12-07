//! Non-debug guest diagnostic for a user-only hardware event on fixed public work.
#[cfg(all(target_os = "linux", target_arch = "x86_64", feature = "client"))]
mod probe {
    use confined_nitro::{config, nsm::Nsm};
    use confined_tee::channel::EvidenceProvider;
    use sha2::{Digest, Sha256};
    use std::io::{self, Read, Write};
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

    const WORDS: usize = 17;
    const BYTES: usize = WORDS * 8;
    type Failure = (u64, u64);
    fn error(stage: u64) -> Failure {
        (stage, io::Error::last_os_error().raw_os_error().unwrap_or(0) as u64)
    }

    // perf_event_attr version 0, 64 bytes. Every unused word is zero.
    // PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS, total enabled/running.
    // Disabled, pinned, exclude kernel, hypervisor and nested KVM guests.
    fn sample(task: i32, cpu: i32, rounds: u64) -> Result<[u64; 3], Failure> {
        let attr = [64u64 << 32, 1, 0, 0, 3, 1 | 4 | 32 | 64 | (1 << 20), 0, 0];
        let fd = unsafe { libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), task, cpu, -1i32, 8u32) };
        if fd < 0 { return Err(error(1)); }
        let event = unsafe { OwnedFd::from_raw_fd(fd as i32) };
        if unsafe { libc::ioctl(event.as_raw_fd(), 0x2400, 0) } < 0 { return Err(error(2)); }
        unsafe {
            std::arch::asm!("2:", "sub {n}, 1", "jnz 2b", n = inout(reg) rounds => _, options(nostack, nomem));
        }
        if unsafe { libc::ioctl(event.as_raw_fd(), 0x2401, 0) } < 0 { return Err(error(3)); }
        let mut result = [0u64; 3];
        let size = size_of_val(&result);
        let n = unsafe { libc::read(event.as_raw_fd(), result.as_mut_ptr().cast(), size) };
        if n < 0 { return Err(error(4)); }
        if n as usize != size { return Err((5, 0)); }
        Ok(result)
    }

    fn measure() -> [u8; BYTES] {
        let mut words = [0u64; WORDS];
        if std::arch::x86_64::__cpuid(0).eax >= 10 {
            words[0] = u64::from(std::arch::x86_64::__cpuid_count(10, 0).eax);
        }
        let cpu = unsafe { libc::sched_getcpu() };
        for (base, task, cpu) in [(1, 0, -1), (9, -1, cpu)] {
            if task == -1 {
                if cpu < 0 || cpu as usize >= libc::CPU_SETSIZE as usize {
                    words[base] = 6;
                    break;
                }
                let mut mask: libc::cpu_set_t = unsafe { std::mem::zeroed() };
                unsafe { libc::CPU_SET(cpu as usize, &mut mask); }
                if unsafe { libc::sched_setaffinity(0, size_of_val(&mask), &mask) } < 0 {
                    words[base] = 6;
                    words[base+1] = error(6).1;
                    break;
                }
            }
            for (i, rounds) in [10000, 110000].into_iter().enumerate() {
                match sample(task, cpu, rounds) {
                    Ok(values) => words[base+2+3*i..base+5+3*i].copy_from_slice(&values),
                    Err((stage, errno)) => {
                        words[base] = stage + 8 * i as u64;
                        words[base+1] = errno;
                        break;
                    }
                }
            }
        }
        let mut bytes = [0; BYTES];
        for (slot, word) in bytes.chunks_exact_mut(8).zip(words) {
            slot.copy_from_slice(&word.to_be_bytes());
        }
        bytes
    }

    fn binding(challenge: &[u8; 32], report: &[u8; BYTES]) -> [u8; 32] {
        let mut digest = Sha256::new();
        digest.update(b"fv-zdr/v3/public-pmu-capability/v1\0");
        digest.update(challenge);
        digest.update(report);
        digest.finalize().into()
    }

    pub fn guest() -> Result<(), Box<dyn std::error::Error>> {
        let mut nsm = Nsm::open().map_err(|_| "NSM open failed")?;
        if nsm.locked_boot_pcrs().map_err(|_| "unlocked PCRs")?.contains(&[0; 48]) { return Err("debug guest".into()); }
        let listener = vsock::VsockListener::bind_with_cid_port(libc::VMADDR_CID_ANY, 5121)?;
        let (mut stream, _) = listener.accept()?;
        let timeout = Some(std::time::Duration::from_secs(30));
        stream.set_read_timeout(timeout)?;
        stream.set_write_timeout(timeout)?;
        let mut challenge = [0; 32];
        stream.read_exact(&mut challenge)?;
        let report = measure();
        let doc = nsm.evidence(binding(&challenge, &report)).map_err(|_| "NSM signing failed")?;
        stream.write_all(&report)?;
        stream.write_all(&(doc.len() as u32).to_be_bytes())?;
        stream.write_all(&doc)?;
        stream.shutdown(std::net::Shutdown::Write)?;
        Ok(())
    }

    pub fn verify(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
        use confined_boundary::{attestation_acceptance, attestation_document, attestation_parser};
        if args.len() != 5 { return Err("expected PCR0 PCR1 PCR2 challenge verification-time".into()); }
        let pcrs = [config::hex(&args[0])?, config::hex(&args[1])?, config::hex(&args[2])?];
        if pcrs.contains(&[0;48]) { return Err("debug measurement".into()); }
        let challenge = config::hex(&args[3])?;
        let mut input = io::stdin().lock();
        let mut bytes = [0; BYTES];
        input.read_exact(&mut bytes)?;
        let mut len = [0;4];
        input.read_exact(&mut len)?;
        let size = u32::from_be_bytes(len) as usize;
        if size == 0 || size > attestation_parser::MAX_DOCUMENT { return Err("invalid quote length".into()); }
        let mut doc = vec![0;size];
        input.read_exact(&mut doc)?;
        if input.read(&mut [0u8;1])? != 0 { return Err("trailing bytes".into()); }
        let accepted = attestation_acceptance::verify(&super::selected_verifier::NativeVerifier,
            include_bytes!("../aws-root.der"), &doc, args[4].parse()?).map_err(|_| "unverified quote")?;
        let payload = attestation_parser::decode(&doc).ok_or("invalid envelope")?.payload;
        let claims = attestation_document::parse(payload).ok_or("invalid claims")?;
        if claims.pcrs != pcrs || accepted.evidence().binding != &binding(&challenge,&bytes) {
            return Err("wrong guest, challenge or record".into());
        }
        let map: serde_cbor::Value = serde_cbor::from_slice(payload)?;
        let serde_cbor::Value::Map(fields) = map else { return Err("invalid claims map".into()); };
        let Some(serde_cbor::Value::Text(module)) = fields.get(&serde_cbor::Value::Text("module_id".into()))
            else { return Err("missing signed module".into()); };
        let words: Vec<u64> = bytes.chunks_exact(8).map(|b| u64::from_be_bytes(b.try_into().unwrap())).collect();
        let readout = |base: usize| serde_json::json!({"stage":words[base], "errno":words[base+1],
            "short_loop": &words[base+2..base+5], "long_loop": &words[base+5..base+8]});
        println!("{}",serde_json::json!({"signed_module":module,"cpuid_0a_eax":words[0],
            "task":readout(1), "cpu":readout(9)}));
        Ok(())
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64", feature = "client"))]
#[allow(dead_code)]
#[path = "../src/verify.rs"]
mod selected_verifier;

fn main() {
    #[cfg(all(target_os = "linux", target_arch = "x86_64", feature = "client"))]
    {
        let args: Vec<_> = std::env::args().skip(1).collect();
        let result = if args.is_empty() { probe::guest() } else { probe::verify(&args) };
        if let Err(e) = result { eprintln!("{e}"); std::process::exit(1); }
    }
}
