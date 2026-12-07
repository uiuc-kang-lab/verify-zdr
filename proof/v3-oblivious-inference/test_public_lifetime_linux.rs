// Appended to a one-second audit build of the staged service. No NSM or reboot.
#[cfg(all(test, target_os = "linux"))]
mod public_lifetime_linux {
    use super::LinuxPlatform;
    use confined_boundary::lifecycle::Platform;
    use std::os::unix::process::ExitStatusExt;
    use std::process::Command;
    use std::time::{Duration, Instant};

    #[test]
    fn interrupted_retirement_wait_still_covers_its_lifetime() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static SIGNALS: AtomicUsize = AtomicUsize::new(0);
        extern "C" fn caught(_: libc::c_int) {
            SIGNALS.fetch_add(1, Ordering::Relaxed);
        }

        // The service test harness is the only process whose disposition
        // changes. Direct signals to this test thread, including on QEMU.
        let process = std::process::id();
        let target = unsafe { libc::syscall(libc::SYS_gettid) } as libc::pid_t;
        let mut action: libc::sigaction = unsafe { std::mem::zeroed() };
        let mut old = std::mem::MaybeUninit::<libc::sigaction>::uninit();
        action.sa_sigaction = caught as *const () as usize;
        assert_eq!(unsafe { libc::sigemptyset(&mut action.sa_mask) }, 0);
        assert_eq!(unsafe { libc::sigaction(libc::SIGUSR1, &action, old.as_mut_ptr()) }, 0);
        let sender = std::thread::spawn(move || {
            for _ in 0..3 {
                std::thread::sleep(Duration::from_millis(100));
                assert_eq!(unsafe { libc::syscall(libc::SYS_tgkill, process, target, libc::SIGUSR1) }, 0);
            }
        });
        let start = Instant::now();
        let mut platform = LinuxPlatform { nsm: None, supervisor: 0 };
        let retire = platform.await_public_retirement();
        let elapsed = start.elapsed();
        let delivered = SIGNALS.load(Ordering::Relaxed);
        sender.join().unwrap();
        assert_eq!(unsafe { libc::sigaction(libc::SIGUSR1, old.as_ptr(), std::ptr::null_mut()) }, 0);
        assert!(retire && elapsed >= Duration::from_secs(1));
        assert!(delivered > 0);
    }

    #[test]
    fn unreaped_exit_and_live_child_use_the_same_retirement_calls() {
        for early in [true, false] {
            let mut child = if early {
                Command::new("true").spawn().unwrap()
            } else {
                Command::new("sleep").arg("30").spawn().unwrap()
            };
            let pid = child.id();
            if early {
                let mut info = std::mem::MaybeUninit::<libc::siginfo_t>::zeroed();
                // Observe the exit for the fixture only. Leave this exact child
                // unreaped, as required by the production supervisor.
                assert_eq!(unsafe { libc::waitid(libc::P_PID, pid, info.as_mut_ptr(),
                    libc::WEXITED | libc::WNOWAIT) }, 0);
            }
            let mut platform = LinuxPlatform { nsm: None, supervisor: 0 };
            let start = Instant::now();
            assert!(platform.await_public_retirement());
            assert!(start.elapsed() >= Duration::from_secs(1));
            platform.request_worker_stop(pid);
            let status = child.wait().unwrap();
            if early { assert!(status.success()); }
            else { assert_eq!(status.signal(), Some(libc::SIGKILL)); }
        }
    }
}
