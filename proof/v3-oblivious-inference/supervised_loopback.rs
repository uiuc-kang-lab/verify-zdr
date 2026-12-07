// Only linked into the supervised audit binary. The held worker cannot
// register its answer until the client authenticates the reserved miss.
static HELD: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
static SAW_MISS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static WORKER_ENTERED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static OBSERVED: (std::sync::Mutex<bool>, std::sync::Condvar) =
    (std::sync::Mutex::new(false), std::sync::Condvar::new());

fn held() -> bool {
    *HELD.get_or_init(|| std::env::var_os("V3_AUDIT_HOLD_RESULT").is_some())
}

fn audit_worker_environment() -> bool {
    if held() {
        WORKER_ENTERED.store(true, std::sync::atomic::Ordering::Release);
        let (seen, _) = OBSERVED.1.wait_timeout_while(
            OBSERVED.0.lock().unwrap(), Duration::from_secs(300), |seen| !*seen,
        ).unwrap();
        assert!(*seen, "no authenticated response while the worker was held");
    }
    fp_environment::establish()
}

fn check_held_control() {
    if held() {
        assert!(WORKER_ENTERED.load(std::sync::atomic::Ordering::Acquire));
        assert!(*OBSERVED.0.lock().unwrap());
        eprintln!("held worker observed an authenticated zero-tag response");
    } else if std::env::var_os("V3_AUDIT_SUPERVISED_RESULT").is_some() {
        if SAW_MISS.load(std::sync::atomic::Ordering::Acquire) {
            eprintln!("authenticated zero-tag miss");
        } else {
            eprintln!("authenticated reference record");
        }
    }
}

fn check_supervised(response: &confined_tee::channel::Response) -> bool {
    if held() {
        assert!(WORKER_ENTERED.load(std::sync::atomic::Ordering::Acquire), "worker must enter before the client receives its miss");
        if response.status() != ResponseStatus::Complete || response.body() != [0u8; 16] {
            return false;
        }
        *OBSERVED.0.lock().unwrap() = true;
        OBSERVED.1.notify_one();
        true
    } else {
        if response.status() != ResponseStatus::Complete { return false; }
        if std::env::var_os("V3_AUDIT_SUPERVISED_RESULT").is_some() && response.body() == [0u8; 16] {
            SAW_MISS.store(true, std::sync::atomic::Ordering::Release);
            return true;
        }
        Some(response.body()) == EXPECTED_RECORD.get().map(|r| r.as_slice())
    }
}
