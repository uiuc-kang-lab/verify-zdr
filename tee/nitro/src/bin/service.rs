#[cfg(target_os = "linux")]
#[path = "service/fp_environment.rs"]
mod fp_environment;

#[cfg(target_os = "linux")]
fn run(mut nsm: confined_nitro::nsm::Nsm) -> Result<(), Box<dyn std::error::Error>> {
    use confined_nitro::{
        config::{Manifest, PORT},
        inference,
        nsm::NsmResolver,
        protocol,
    };
    use confined_tee::artifacts::authenticate_private_copy;
    use sha2::{Digest, Sha256};
    use std::{fs::File, io::Read, os::fd::AsRawFd};
    if !fp_environment::establish() {
        return Err("floating-point environment".into());
    }
    let mut manifest_bytes = Vec::new();
    File::open("/deployment.json")?
        .take(16385)
        .read_to_end(&mut manifest_bytes)?;
    if manifest_bytes.len() > 16384 {
        return Err("manifest".into());
    }
    let manifest: Manifest = serde_json::from_slice(&manifest_bytes)?;
    let identity = manifest.identity()?;
    let mut executable = File::open(std::env::current_exe()?)?;
    let mut hasher = Sha256::new();
    let mut chunk = [0; 65536];
    loop {
        let n = executable.read(&mut chunk)?;
        if n == 0 {
            break;
        }
        hasher.update(&chunk[..n]);
    }
    if <[u8; 32]>::from(hasher.finalize()) != identity.executable {
        return Err("executable identity".into());
    }
    if confined_nitro::inference::tokenizer_digest() != identity.tokenizer {
        return Err("tokenizer identity".into());
    }
    let model = authenticate_private_copy(
        &mut File::open("/model.bf16")?,
        manifest.model_bytes,
        manifest.model_bytes,
        identity.model,
    )?;
    let listener = vsock::VsockListener::bind_with_cid_port(libc::VMADDR_CID_ANY, PORT)?;
    // Exactly one accept. No restart loop, forking, or reuse after any failure.
    let (mut stream, _) = listener.accept()?;
    drop(listener);
    let fd = stream.as_raw_fd();
    let mut workspace=inference::Workspace::new().map_err(|_|"workspace")?;
    let mut producer=workspace.producer(model.bytes(),|| {
        let mut pfd=libc::pollfd { fd,events:libc::POLLRDHUP,revents:0 };
        // SAFETY: pfd points to one initialized pollfd for this live stream.
        // Cancellation is an unconstrained boolean in the proof: it can suppress
        // a response, but cannot choose a different successful response body.
        let result=unsafe { libc::poll(&mut pfd,1,0) };
        result<0 || pfd.revents & (libc::POLLRDHUP|libc::POLLHUP|libc::POLLERR|libc::POLLNVAL)!=0
    }).map_err(|_|"producer")?;
    if !fp_environment::valid() {
        return Err("floating-point environment".into());
    }
    protocol::serve_model(&mut stream,identity,&mut nsm,Box::new(NsmResolver),&mut producer)?;
    Ok(())
}

#[cfg(target_os = "linux")]
fn harden_before_fork() -> std::io::Result<()> {
    let limit = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    // SAFETY: scalar arguments / a valid initialized rlimit. Both settings are
    // inherited by the worker; failure occurs before any secret is created.
    if unsafe { libc::setrlimit(libc::RLIMIT_CORE, &limit) } != 0
        || unsafe { libc::prctl(libc::PR_SET_DUMPABLE, 0, 0, 0, 0) } != 0
    {
        return Err(std::io::Error::last_os_error());
    }
    // Inherited SIG_IGN/SA_NOCLDWAIT would auto-reap children and destroy the
    // PID-ownership argument used after a wait error. Reset it before forking.
    // SAFETY: sigaction/sigset_t are plain C records; zero initializes flags and
    // optional restorer, sigemptyset initializes the mask, and pointers live
    // through each call. There are no threads or children created by us yet.
    let mut child_action: libc::sigaction = unsafe { std::mem::zeroed() };
    child_action.sa_sigaction = libc::SIG_DFL;
    if unsafe { libc::sigemptyset(&mut child_action.sa_mask) } != 0
        || unsafe { libc::sigaction(libc::SIGCHLD, &child_action, std::ptr::null_mut()) } != 0
    {
        return Err(std::io::Error::last_os_error());
    }
    // Remove unknown inherited descriptors as well as the standard streams.
    // A kernel without close_range support fails before NSM or any secret work.
    // SAFETY: close_range takes integer bounds/flags; this is still single-threaded.
    if unsafe { libc::syscall(libc::SYS_close_range, 3u32, u32::MAX, 0u32) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    // Boot-provided stdout/stderr may be connected to a console. Remove those
    // output paths before NSM/crypto/inference initialization, including abort
    // diagnostics that bypass the Rust panic hook.
    // SAFETY: the path is NUL terminated; open takes scalar flags.
    let null = unsafe { libc::open(c"/dev/null".as_ptr(), libc::O_RDWR | libc::O_CLOEXEC) };
    if null < 0 {
        return Err(std::io::Error::last_os_error());
    }
    for target in 0..=2 {
        // SAFETY: descriptors are scalar values; null is an owned valid fd.
        if unsafe { libc::dup2(null, target) } < 0 {
            let error = std::io::Error::last_os_error();
            if null > 2 {
                // SAFETY: close our fd, which has not been closed earlier.
                unsafe { libc::close(null) };
            }
            return Err(error);
        }
    }
    if null > 2 {
        // SAFETY: duplicated fd is no longer needed; 0, 1, 2 remain open.
        unsafe { libc::close(null) };
    }
    Ok(())
}

// This small syscall adapter is the explicitly trusted mapping for the checked
// lifecycle::Platform contract. Its state is initialized once by measured main.
#[cfg(target_os = "linux")]
struct LinuxPlatform {
    nsm: Option<confined_nitro::nsm::Nsm>,
    supervisor: libc::pid_t,
}

#[cfg(target_os = "linux")]
impl confined_boundary::lifecycle::Platform for LinuxPlatform {
    fn harden(&mut self) -> bool {
        harden_before_fork().is_ok()
    }

    fn probe_nsm(&mut self) -> bool {
        // DescribeNSM only: no GetRandom, model, listener, key or request here.
        self.nsm = confined_nitro::nsm::Nsm::open().ok();
        self.nsm.is_some()
    }

    fn fork_once(&mut self) -> confined_boundary::lifecycle::Fork {
        use confined_boundary::lifecycle::Fork;
        // SAFETY: the checked caller has hardened this single-threaded process
        // and has not entered session work. No live lock guards span the fork.
        self.supervisor = unsafe { libc::getpid() };
        let child = unsafe { libc::fork() };
        if child == 0 {
            Fork::Worker
        } else {
            // The supervisor retains neither an NSM descriptor nor any secret
            // session state. The child's inherited descriptor is independent.
            drop(self.nsm.take());
            if child > 0 { Fork::Supervisor(child as u32) } else { Fork::Failed }
        }
    }

    fn protect_child(&mut self) -> bool {
        // SAFETY: scalar prctl/getppid arguments. Check the parent again after
        // installing PDEATHSIG so a parent death in that interval fails closed.
        unsafe { libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL, 0, 0, 0) == 0
            && libc::getppid() == self.supervisor }
    }

    fn session(&mut self) -> bool {
        match self.nsm.take() {
            Some(nsm) => run(nsm).is_ok(),
            None => false,
        }
    }

    fn wait_worker(&mut self, pid: u32) -> confined_boundary::lifecycle::Wait {
        use confined_boundary::lifecycle::Wait;
        // SAFETY: pid comes from the one successful fork and is in pid_t range;
        // a null status pointer is allowed. There is no other child reaper.
        let result = unsafe { libc::waitpid(pid as libc::pid_t, std::ptr::null_mut(), 0) };
        if result == pid as libc::pid_t {
            Wait::Finished
        } else if result < 0 && std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
            Wait::Interrupted
        } else {
            Wait::Failed
        }
    }

    fn request_worker_stop(&mut self, pid: u32) {
        // SAFETY: the verified controller passes the same unreaped child PID.
        // Signal failure is deliberately not interpreted as worker death. Even
        // successful kill only queues the signal; confinement must survive both.
        unsafe { libc::kill(pid as libc::pid_t, libc::SIGKILL) };
    }

    fn poweroff(&mut self) -> bool {
        // The controller permits this call only after a real DescribeNSM probe.
        // Tests never instantiate this adapter or execute the service main.
        // SAFETY: reboot takes one scalar command, no pointers.
        unsafe { libc::reboot(libc::LINUX_REBOOT_CMD_POWER_OFF) };
        // Successful shutdown cannot return. Every returned result, including
        // an unexpected zero, must park instead of returning to bootstrap.
        false
    }

    fn park(&mut self) {
        std::thread::park();
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    #[cfg(target_os = "linux")]
    {
        let mut platform = LinuxPlatform { nsm: None, supervisor: 0 };
        // All decisions, including EINTR-only waiting and permanent parking,
        // are made by the checked controller. Main cannot restart its result.
        let status = confined_boundary::lifecycle::execute(&mut platform);
        std::process::exit(i32::from(status));
    }
    #[cfg(not(target_os = "linux"))]
    {
        eprintln!("Nitro service requires Linux and /dev/nsm");
        std::process::exit(1);
    }
}
