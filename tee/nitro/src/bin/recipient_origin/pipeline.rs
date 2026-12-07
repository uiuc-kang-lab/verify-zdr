//! One measured genuine-role acquisition. All plaintext descriptors are local
//! pipes. Only the framed client's authenticated service transport reaches Relay.
use super::relay::Relay;
use sha2::{Digest, Sha256};
use std::fs::{self, DirBuilder, File};
use std::io::{self, Write};
use std::mem::{self, size_of};
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, OwnedFd};
use std::os::unix::fs::DirBuilderExt;
use std::os::unix::net::UnixDatagram;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::time::Duration;
use zeroize::Zeroizing;

const CLIENT: &str = "/opt/v3/nitro-framed-client";
const GATE: &str = "/opt/v3/v3-addressed-balanced-gate";
const POLICY: &str = "/opt/v3/policy.json";
const STAGE: &str = "/opt/v3/closed-stage-x86_64.elf";
const READER: &str = "/opt/v3/fixed-pipe-reads-x86_64.elf";
const STAGE_HASH: &str = "df4f3aa09a625c1cbef41827c487a549203dff7fb3ddec2cf3038d711b16a830";
const READER_HASH: &str = "f5072e977957c54783e510395fd0533d07f5cbac6f77b1300993fe340c1d20ef";
const SECOND: i64 = 1_000_000_000;

fn invalid() -> io::Error {
    io::Error::other("private acquisition failed")
}

fn record(case_id: u8) -> io::Result<[u8; 65]> {
    match case_id {
        0 => {
            let mut bytes = [b' '; 65];
            bytes[0] = 64;
            let prompt = b"What is 2 + 2?";
            bytes[1..1 + prompt.len()].copy_from_slice(prompt);
            Ok(bytes)
        }
        1 => {
            let mut bytes = [b'x'; 65];
            bytes[0] = 65;
            Ok(bytes)
        }
        _ => Err(invalid()),
    }
}

pub(super) fn now() -> io::Result<i64> {
    let mut ts = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(ts.tv_sec * SECOND + ts.tv_nsec)
}

fn until(target: i64) -> io::Result<Duration> {
    let ns = target - now()?;
    if ns <= 0 {
        return Err(io::ErrorKind::TimedOut.into());
    }
    Ok(Duration::from_nanos(ns as u64))
}

fn wait_until(target: i64) -> io::Result<()> {
    let ts = libc::timespec {
        tv_sec: target / SECOND,
        tv_nsec: target % SECOND,
    };
    loop {
        let r = unsafe {
            libc::clock_nanosleep(
                libc::CLOCK_MONOTONIC,
                libc::TIMER_ABSTIME,
                &ts,
                std::ptr::null_mut(),
            )
        };
        match r {
            0 => return Ok(()),
            libc::EINTR => continue,
            error => return Err(io::Error::from_raw_os_error(error)),
        }
    }
}

fn pipe() -> io::Result<(File, File)> {
    let mut fd = [-1; 2];
    if unsafe { libc::pipe2(fd.as_mut_ptr(), libc::O_CLOEXEC) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(unsafe { (File::from_raw_fd(fd[0]), File::from_raw_fd(fd[1])) })
}

// A listener or pidfd can already be readable when the deadline expires.
// A final zero-time ppoll then observes that state without extending the wait.
#[inline(never)]
pub(super) fn wait_readable(fd: BorrowedFd<'_>, limit: i64) -> io::Result<()> {
    let mut event = libc::pollfd {
        fd: fd.as_raw_fd(),
        events: libc::POLLIN,
        revents: 0,
    };
    loop {
        let remaining = limit.saturating_sub(now()?).max(0);
        let timeout = libc::timespec {
            tv_sec: remaining / SECOND,
            tv_nsec: remaining % SECOND,
        };
        let n = unsafe { libc::ppoll(&mut event, 1, &timeout, std::ptr::null()) };
        if n == 1 {
            return if event.revents == libc::POLLIN || event.revents == libc::POLLIN | libc::POLLHUP
            {
                Ok(())
            } else {
                Err(invalid())
            };
        }
        if n == 0 {
            return Err(io::ErrorKind::TimedOut.into());
        }
        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted {
            return Err(error);
        }
        if remaining == 0 {
            return Err(io::ErrorKind::TimedOut.into());
        }
    }
}

struct Process {
    child: Child,
    pidfd: OwnedFd,
}

impl Process {
    fn new(mut child: Child) -> io::Result<Self> {
        // This process is the sole reaper. An exited, unreaped child's PID
        // remains allocated while we acquire its CLOEXEC lifecycle descriptor.
        let fd = unsafe { libc::syscall(libc::SYS_pidfd_open, child.id(), 0u32) };
        if fd < 0 {
            let error = io::Error::last_os_error();
            Self::stop(&mut child);
            return Err(error);
        }
        Ok(Self {
            child,
            pidfd: unsafe { OwnedFd::from_raw_fd(fd as i32) },
        })
    }

    #[inline(never)]
    fn wait(&mut self, limit: i64) -> io::Result<ExitStatus> {
        wait_readable(self.pidfd.as_fd(), limit)?;
        self.child.wait()
    }

    fn stop(child: &mut Child) {
        // Child::kill checks its cached exit status before signaling. A
        // previously waited child is never signaled using a recycled PID.
        let _ = child.kill();
        let _ = child.wait();
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        Self::stop(&mut self.child);
    }
}

struct NoticeDir(PathBuf);
impl Drop for NoticeDir {
    fn drop(&mut self) {
        let _ = fs::remove_file(self.0.join("notice"));
        let _ = fs::remove_dir(&self.0);
    }
}

fn notice() -> io::Result<(NoticeDir, UnixDatagram)> {
    // Exclusively created inside the guest rootfs. The host has no pathname.
    let path = PathBuf::from(format!("/v3-checkpoint-{}", std::process::id()));
    DirBuilder::new().mode(0o700).create(&path)?;
    let dir = NoticeDir(path);
    let socket = UnixDatagram::bind(dir.0.join("notice"))?;
    credentials(&socket)?;
    Ok((dir, socket))
}

fn credentials(socket: &UnixDatagram) -> io::Result<()> {
    let value: libc::c_int = 1;
    if unsafe {
        libc::setsockopt(
            socket.as_raw_fd(),
            libc::SOL_SOCKET,
            libc::SO_PASSCRED,
            (&value as *const libc::c_int).cast(),
            size_of::<libc::c_int>() as _,
        )
    } < 0
    {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn receive_notice(socket: &UnixDatagram, pid: u32, limit: i64) -> io::Result<u8> {
    // The kernel supplies SCM_CREDENTIALS for this private sender.
    loop {
        socket.set_read_timeout(Some(until(limit)?))?;
        let mut byte = [0xffu8; 1];
        let mut control = [0usize; 8];
        let mut iov = libc::iovec {
            iov_base: byte.as_mut_ptr().cast(),
            iov_len: 1,
        };
        let mut msg: libc::msghdr = unsafe { mem::zeroed() };
        msg.msg_iov = &mut iov;
        msg.msg_iovlen = 1;
        msg.msg_control = control.as_mut_ptr().cast();
        msg.msg_controllen = size_of_val(&control);
        let n = unsafe { libc::recvmsg(socket.as_raw_fd(), &mut msg, 0) };
        if n < 0 {
            let error = io::Error::last_os_error();
            if error.kind() == io::ErrorKind::Interrupted {
                continue;
            }
            return Err(error);
        }
        if n != 1 || msg.msg_flags & (libc::MSG_TRUNC | libc::MSG_CTRUNC) != 0 || byte[0] > 1 {
            return Err(invalid());
        }
        unsafe {
            let c = libc::CMSG_FIRSTHDR(&msg);
            if c.is_null()
                || (*c).cmsg_level != libc::SOL_SOCKET
                || (*c).cmsg_type != libc::SCM_CREDENTIALS
                || (*c).cmsg_len != libc::CMSG_LEN(size_of::<libc::ucred>() as _) as _
                || !libc::CMSG_NXTHDR(&msg, c).is_null()
            {
                return Err(invalid());
            }
            let cred = libc::CMSG_DATA(c).cast::<libc::ucred>().read_unaligned();
            if cred.pid != pid as i32 || cred.uid != libc::geteuid() {
                return Err(invalid());
            }
        }
        return Ok(byte[0]);
    }
}

// Both pinned x86-64 shared objects have no relocations. Their entry points
// reside in the 0x1000 text page and the reader loads four RIP-relative demands
// in the 0x2000 read-only page. Static guest executables need no dynamic loader.
struct Image(*mut libc::c_void);
impl Image {
    fn load(path: &Path, length: usize, hash: &str) -> io::Result<Self> {
        let file = fs::read(path)?;
        if file.len() != length
            || format!("{:x}", Sha256::digest(&file)) != hash
            || unsafe { libc::sysconf(libc::_SC_PAGESIZE) } != 4096
        {
            return Err(invalid());
        }
        let ptr = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                8192,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if ptr == libc::MAP_FAILED {
            return Err(io::Error::last_os_error());
        }
        let image = Self(ptr);
        unsafe {
            std::ptr::copy_nonoverlapping(file.as_ptr().add(4096), ptr.cast::<u8>(), 8192);
            if libc::mprotect(ptr, 4096, libc::PROT_READ | libc::PROT_EXEC) < 0
                || libc::mprotect(ptr.add(4096), 4096, libc::PROT_READ) < 0
            {
                return Err(io::Error::last_os_error());
            }
        }
        Ok(image)
    }
}
impl Drop for Image {
    fn drop(&mut self) {
        unsafe {
            libc::munmap(self.0, 8192);
        }
    }
}

fn stage_slots(
    stage: &Image,
    reader: &Image,
    closed: &File,
    bit: u8,
    cutoff: i64,
    observed: i64,
    limit: i64,
) -> io::Result<Zeroizing<[u8; 4480]>> {
    let mut state = Zeroizing::new([0u64; 130]); // 1040 bytes, aligned to 8
    let mut slots = Zeroizing::new([0u64; 560]); // four zero-filled aligned 1120-byte slots
    let (source, published) = pipe()?;
    let guard = published.try_clone()?;
    unsafe {
        type Stage = unsafe extern "C" fn(i32, *mut u64) -> i32;
        let read: Stage = mem::transmute(stage.0);
        let forbidden: unsafe extern "C" fn(*const u64, u32) -> i32 =
            mem::transmute(stage.0.add(0x4f));
        let publish: Stage = mem::transmute(stage.0.add(0x62));
        if read(closed.as_raw_fd(), state.as_mut_ptr()) != 0
            || forbidden(state.as_ptr(), bit.into()) != 0
        {
            return Err(invalid());
        }
        let probe: unsafe extern "C" fn(i32, *mut u64, i64, i32) -> i32 = mem::transmute(reader.0);
        // Start the reader on the live pipe. It can observe the interval between
        // publication and guard retirement. Both follow absolute guest deadlines.
        std::thread::scope(|scope| -> io::Result<()> {
            let producer =
                std::thread::Builder::new().spawn_scoped(scope, move || -> io::Result<()> {
                    wait_until((cutoff + 500_000_000).max(observed + 2_000_000))?;
                    if publish(published.as_raw_fd(), state.as_mut_ptr()) != 0 {
                        return Err(invalid());
                    }
                    drop(published);
                    wait_until(cutoff + SECOND)?;
                    drop(guard);
                    Ok(())
                })?;
            let rc = probe(source.as_raw_fd(), slots.as_mut_ptr(), limit, 0);
            producer.join().map_err(|_| invalid())??;
            if rc != 0 {
                return Err(invalid());
            }
            Ok(())
        })?;
        let mut bytes = Zeroizing::new([0u8; 4480]);
        std::ptr::copy_nonoverlapping(slots.as_ptr().cast::<u8>(), bytes.as_mut_ptr(), bytes.len());
        Ok(bytes)
    }
}

fn private_cpus() -> io::Result<(libc::cpu_set_t, usize)> {
    let mut set: libc::cpu_set_t = unsafe { mem::zeroed() };
    unsafe {
        if libc::sched_getaffinity(0, size_of_val(&set), &mut set) != 0 {
            return Err(io::Error::last_os_error());
        }
        if libc::CPU_COUNT(&set) < 2 {
            return Err(invalid());
        }
        let cpu = (0..libc::CPU_SETSIZE as usize)
            .rev()
            .find(|&n| libc::CPU_ISSET(n, &set))
            .ok_or_else(invalid)?;
        libc::CPU_CLR(cpu, &mut set);
        Ok((set, cpu))
    }
}

pub fn acquire(case_id: u8) -> io::Result<(Zeroizing<[u8; 4480]>, [u8; 32])> {
    let input = record(case_id)?;
    let stage = Image::load(Path::new(STAGE), 12952, STAGE_HASH)?;
    let reader = Image::load(Path::new(READER), 13024, READER_HASH)?;
    let (dir, observer) = notice()?;
    let (private, cpu) = private_cpus()?;
    let relay = Relay::start()?;
    let (frame_in, frame_out) = pipe()?;
    let (decoded, gate_writer) = pipe()?;
    let mut gate = Process::new(
        Command::new(GATE)
            .env_clear()
            .stdin(frame_in)
            .stdout(gate_writer)
            .stderr(Stdio::null())
            .spawn()?,
    )?;
    let (stdin, mut writer) = pipe()?;
    writer.write_all(&input)?;
    drop(writer);
    let cutoff = now()? + 210 * SECOND;
    let limit = cutoff + 45 * SECOND;
    let fd = frame_out.as_raw_fd();
    if fd < 3 {
        return Err(invalid());
    }
    let mut cmd = Command::new(CLIENT);
    cmd.env_clear()
        .args([POLICY, &relay.address().to_string(), "2"])
        .env("V3_CHECKPOINT_SOCKET", dir.0.join("notice"))
        .env("V3_CHECKPOINT_MONOTONIC_NS", cutoff.to_string())
        .env("V3_NOTIFICATION_CPU", cpu.to_string())
        .env("V3_TRUSTED_CLIENT_ROLE", "genuine")
        .env("V3_PRIVATE_FRAME_FD", fd.to_string())
        .stdin(stdin)
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    // Only the client gets this one extra CLOEXEC pipe, with its private CPU mask.
    unsafe {
        cmd.pre_exec(move || {
            if libc::fcntl(fd, libc::F_SETFD, 0) < 0
                || libc::sched_setaffinity(0, size_of_val(&private), &private) < 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut client = Process::new(cmd.spawn()?)?;
    drop(cmd);
    drop(frame_out);
    let bit = receive_notice(&observer, client.child.id(), limit)?;
    let observed = now()?;
    if observed < cutoff + 100_000_000 || bit != 1 - case_id {
        return Err(invalid());
    }
    if !client.wait(limit)?.success()
        || gate.wait(limit)?.code() != Some(if bit == 1 { 0 } else { 65 })
    {
        return Err(invalid());
    }
    until(limit)?;
    let slots = stage_slots(&stage, &reader, &decoded, bit, cutoff, observed, limit)?;
    Ok((slots, relay.finish()?))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../proof/v3-oblivious-inference")
    }

    #[test]
    fn inputs_equal_both_enrolled_fixtures() {
        for (case, name) in [(0, "admitted"), (1, "refused")] {
            let bytes = fs::read(
                fixture_root()
                    .join("native-gate-fixture")
                    .join(name)
                    .join("private.record"),
            )
            .unwrap();
            assert_eq!(record(case).unwrap().as_slice(), bytes.as_slice());
        }
        assert!(record(2).is_err());
    }

    #[test]
    fn native_publish_and_read_both_classes() {
        let root = fixture_root();
        let stage = Image::load(&root.join("closed-stage-x86_64.elf"), 12952, STAGE_HASH).unwrap();
        let reader = Image::load(
            &root.join("fixed-pipe-reads-x86_64.elf"),
            13024,
            READER_HASH,
        )
        .unwrap();
        let test = |data: &[u8], bit| {
            let (r, mut w) = pipe().unwrap();
            w.write_all(data).unwrap();
            drop(w);
            let t = now().unwrap();
            stage_slots(&stage, &reader, &r, bit, t - SECOND, t, t + SECOND)
        };
        for data in [b"12345".as_slice(), b""] {
            let slots = test(data, u8::from(!data.is_empty())).unwrap();
            confined_nitro::recipient::validate_slots(&slots, false).unwrap();
            let mut recovered = Vec::new();
            for chunk in slots.chunks_exact(1120) {
                let width = u64::from_ne_bytes(chunk[1088..1096].try_into().unwrap()) as usize;
                recovered.extend_from_slice(&chunk[..width]);
            }
            assert_eq!(recovered, data);
        }
        assert!(test(b"private", 0).is_err());
        assert!(test(&[7; 1025], 1).is_err());
    }

    #[test]
    fn notice_credentials_width_and_deadline() {
        let (rx, tx) = UnixDatagram::pair().unwrap();
        credentials(&rx).unwrap();
        let pid = std::process::id();
        tx.send(&[1]).unwrap();
        assert_eq!(
            receive_notice(&rx, pid, now().unwrap() + SECOND).unwrap(),
            1
        );
        for (msg, expected_pid) in [(&[1u8, 0][..], pid), (&[0][..], pid + 1), (&[2][..], pid)] {
            tx.send(msg).unwrap();
            assert!(receive_notice(&rx, expected_pid, now().unwrap() + SECOND).is_err());
        }
        assert!(receive_notice(&rx, pid, now().unwrap() + 1_000_000).is_err());
    }

    #[test]
    #[ignore = "set V3_TEST_RECEIPT_GATE to a local enrolled balanced gate"]
    fn real_gate_decodes_before_native_stage() {
        let binary = std::env::var_os("V3_TEST_RECEIPT_GATE").unwrap();
        assert_eq!(
            format!("{:x}", Sha256::digest(fs::read(&binary).unwrap())),
            "4b59ef1117734ecab5a13c3a34fa692747322a2f2dff745836f09b6047b98e80"
        );
        let root = fixture_root();
        let stage = Image::load(&root.join("closed-stage-x86_64.elf"), 12952, STAGE_HASH).unwrap();
        let reader = Image::load(
            &root.join("fixed-pipe-reads-x86_64.elf"),
            13024,
            READER_HASH,
        )
        .unwrap();
        for bit in [0u8, 1] {
            let (input, mut frame) = pipe().unwrap();
            let (decoded, output) = pipe().unwrap();
            let mut gate = Process::new(
                Command::new(&binary)
                    .stdin(input)
                    .stdout(output)
                    .stderr(Stdio::null())
                    .spawn()
                    .unwrap(),
            )
            .unwrap();
            let mut packet = [0u8; 17];
            if bit != 0 {
                packet[0] = 1;
                for (word, dest) in [0x56334131u32, 2, 0, 1]
                    .iter()
                    .zip(packet[1..].chunks_exact_mut(4))
                {
                    dest.copy_from_slice(&word.to_be_bytes());
                }
            }
            frame.write_all(&packet).unwrap();
            drop(frame);
            let t = now().unwrap();
            assert_eq!(
                gate.wait(t + 5 * SECOND).unwrap().code(),
                Some(if bit != 0 { 0 } else { 65 })
            );
            let slots = stage_slots(
                &stage,
                &reader,
                &decoded,
                bit,
                t - SECOND,
                t,
                t + 5 * SECOND,
            )
            .unwrap();
            confined_nitro::recipient::validate_slots(&slots, false).unwrap();
            assert_eq!(slots[1088], bit);
        }
    }

    #[test]
    fn pidfd_observes_and_reaps_the_owned_child() {
        let mut process =
            Process::new(Command::new("sh").args(["-c", "exit 7"]).spawn().unwrap()).unwrap();
        let flags = unsafe { libc::fcntl(process.pidfd.as_raw_fd(), libc::F_GETFD) };
        assert!(flags >= 0 && flags & libc::FD_CLOEXEC != 0);
        assert_eq!(
            process.wait(now().unwrap() + 5 * SECOND).unwrap().code(),
            Some(7)
        );
        // Linux keeps a reaped pidfd readable with HUP. Child::wait returns its
        // cached original status even when the caller's deadline has passed.
        assert_eq!(process.wait(i64::MIN).unwrap().code(), Some(7));
        assert_eq!(
            unsafe { libc::waitpid(process.child.id() as _, std::ptr::null_mut(), libc::WNOHANG) },
            -1
        );
        assert_eq!(
            io::Error::last_os_error().raw_os_error(),
            Some(libc::ECHILD)
        );
    }

    #[test]
    fn readable_checks_a_ready_descriptor_at_expiry_and_rejects_hup_alone() {
        use std::io::Read;
        let (mut source, mut writer) = pipe().unwrap();
        assert_eq!(
            wait_readable(source.as_fd(), i64::MIN).unwrap_err().kind(),
            io::ErrorKind::TimedOut
        );
        writer.write_all(b"x").unwrap();
        drop(writer);
        wait_readable(source.as_fd(), i64::MIN).unwrap();
        source.read_exact(&mut [0; 1]).unwrap();
        assert!(wait_readable(source.as_fd(), i64::MIN).is_err());
    }

    #[test]
    fn child_timeout_reaps() {
        let mut child = Process::new(Command::new("sleep").arg("30").spawn().unwrap()).unwrap();
        let pid = child.child.id();
        assert_eq!(
            child.wait(now().unwrap() + 1_000_000).unwrap_err().kind(),
            io::ErrorKind::TimedOut
        );
        drop(child);
        assert_eq!(
            unsafe { libc::waitpid(pid as _, std::ptr::null_mut(), libc::WNOHANG) },
            -1
        );
        assert_eq!(
            io::Error::last_os_error().raw_os_error(),
            Some(libc::ECHILD)
        );
    }
}
