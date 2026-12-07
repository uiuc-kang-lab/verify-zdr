//! Executable one-worker lifecycle. Linux/Nitro calls are explicit primitive
//! obligations; the control flow below is the production service's controller.
//! This proves safety of every returning step, not shutdown/wait liveness.
use vstd::prelude::*;

verus! {
#[derive(Debug, PartialEq, Eq)]
pub enum Role { Bootstrap, Worker, Supervisor, ForkFailed }
#[derive(Debug, PartialEq, Eq)]
pub enum Fork { Worker, Supervisor(u32), Failed }
#[derive(Debug, PartialEq, Eq)]
pub enum Wait { Interrupted, Finished, Failed }

/// Ghost observations of primitive effects, not flags supplied by the client.
/// `residuals_possible` deliberately stays true after worker exit: freed pages,
/// compiler spills and failed wipes can remain in the enclave until teardown.
pub ghost struct Snapshot {
    pub hardened: bool,
    pub nsm: bool,
    pub private_memory: bool,
    pub role: Role,
    pub forks: nat,
    pub sessions: nat,
    pub parent_guard: bool,
    pub child: Option<u32>,
    pub stop_attempted: bool,
    pub shutdown_attempted: bool,
    pub disposed: bool,
    pub residuals_possible: bool,
    pub parks: nat,
}

pub open spec fn fresh(s: Snapshot) -> bool {
    !s.hardened && !s.nsm && !s.private_memory && s.role == Role::Bootstrap
        && s.forks == 0 && s.sessions == 0 && !s.parent_guard
        && s.child is None && !s.stop_attempted && !s.shutdown_attempted
        && !s.disposed && !s.residuals_possible && s.parks == 0
}

/// Conditional confinement: the hardware/guest-OS primitive guarantees private
/// memory while resident, and teardown removes every residual in that epoch.
/// This is not a claim that a software wipe has erased every machine copy.
pub open spec fn confined(s: Snapshot) -> bool {
    (s.residuals_possible ==> s.private_memory && s.hardened && s.nsm)
        && (s.disposed ==> !s.residuals_possible)
}

pub open spec fn valid(s: Snapshot) -> bool {
    &&& s.forks <= 1 && s.sessions <= 1
    &&& s.sessions > 0 ==> s.role == Role::Worker && s.parent_guard && s.hardened && s.nsm
    &&& s.forks > 0 ==> s.hardened && s.nsm && s.private_memory
    &&& s.role == Role::Supervisor ==> s.sessions == 0
    &&& s.shutdown_attempted ==> s.role != Role::Worker && s.hardened && s.nsm
    &&& s.parks > 0 ==> s.shutdown_attempted && !s.disposed
    &&& confined(s)
}

/// Narrow, separately audited platform mapping (see nitro/LIFECYCLE.md).
/// Each contract describes one call's local effect, never the controller's
/// safety conclusion. Plain Rust adapter implementations are a trusted boundary.
pub trait Platform {
    spec fn snapshot(&self) -> Snapshot;

    /// A-LINUX-HARDEN: success disables dumps and redirects 0..2 to /dev/null,
    /// closes all other inherited descriptors, resets SIGCHLD without auto-reap,
    /// and exposes no secret bytes.
    fn harden(&mut self) -> (ok: bool)
        requires fresh(old(self).snapshot()),
        ensures final(self).snapshot() == (Snapshot { hardened: ok, ..old(self).snapshot() }),
    ;
    /// A-NITRO-PRIVATE: real DescribeNSM success in the measured guest identifies
    /// the protected memory epoch. No entropy, model or request is read here.
    /// A-GUEST-OS: no swap/dumps/debugger/host mapping; protection persists across
    /// fork, exit, errors, aborts, signals and scheduler pauses until teardown.
    fn probe_nsm(&mut self) -> (ok: bool)
        requires old(self).snapshot().hardened, old(self).snapshot().forks == 0,
            old(self).snapshot().sessions == 0, !old(self).snapshot().residuals_possible,
        ensures final(self).snapshot() == (Snapshot { nsm: ok, private_memory: ok, ..old(self).snapshot() }),
    ;
    /// A-FORK: exactly one child (or none on failure), both continuing at this
    /// return site. No hidden worker, thread, snapshot, exec or later restart.
    /// These preconditions are obligations on the checked caller, not claims
    /// that Linux itself refuses unsafe/repeated fork calls.
    fn fork_once(&mut self) -> (branch: Fork)
        requires valid(old(self).snapshot()), old(self).snapshot().hardened,
            old(self).snapshot().nsm, old(self).snapshot().forks == 0,
            old(self).snapshot().sessions == 0, !old(self).snapshot().residuals_possible,
            !old(self).snapshot().shutdown_attempted,
        ensures match branch {
            Fork::Worker => final(self).snapshot() == (Snapshot { role: Role::Worker,
                forks: 1, residuals_possible: true, ..old(self).snapshot() }),
            Fork::Supervisor(pid) => pid > 0 && final(self).snapshot() == (Snapshot {
                role: Role::Supervisor, child: Some(pid), forks: 1,
                residuals_possible: true, ..old(self).snapshot() }),
            Fork::Failed => final(self).snapshot() == (Snapshot {
                role: Role::ForkFailed, forks: 1, ..old(self).snapshot() }),
        },
    ;
    /// A-PDEATH: SIGKILL-on-parent-death plus a parent-ID recheck closes the
    /// installation race. A false result cannot authorize secret processing.
    fn protect_child(&mut self) -> (ok: bool)
        requires old(self).snapshot().role == Role::Worker, old(self).snapshot().sessions == 0,
        ensures final(self).snapshot() == (Snapshot { parent_guard: ok, ..old(self).snapshot() }),
    ;
    /// Actual run(nsm) callback. The controller proves this call is reachable
    /// only once, after hardening/fork/child protection. Its protocol/output
    /// correctness is a separate composed proof, not assumed by this contract.
    /// A-SESSION-FRAME: it does not fork, restore snapshots, change process
    /// protection or start another service. Abort/kill need not return here;
    /// the supervisor observes every child exit with the same wait primitive.
    fn session(&mut self) -> (ok: bool)
        requires valid(old(self).snapshot()), old(self).snapshot().role == Role::Worker,
            old(self).snapshot().hardened, old(self).snapshot().nsm,
            old(self).snapshot().parent_guard, old(self).snapshot().sessions == 0,
            !old(self).snapshot().shutdown_attempted,
        ensures final(self).snapshot() == (Snapshot {
            sessions: old(self).snapshot().sessions + 1, residuals_possible: true,
            ..old(self).snapshot() }),
    ;
    /// A-WAIT: waitpid targets this exact child; Finished includes all exit
    /// reasons (return, panic/OOM abort, fatal signal). Failed does not mean dead.
    fn wait_worker(&mut self, pid: u32) -> (result: Wait)
        requires old(self).snapshot().role == Role::Supervisor,
            old(self).snapshot().child == Some(pid), !old(self).snapshot().shutdown_attempted,
        ensures final(self).snapshot() == match result {
            Wait::Finished => Snapshot { child: None, ..old(self).snapshot() },
            _ => old(self).snapshot(),
        },
    ;
    /// Request SIGKILL after a wait failure. Even success only queues a signal;
    /// this contract deliberately does NOT assert that the worker is gone.
    fn request_worker_stop(&mut self, pid: u32)
        requires old(self).snapshot().role == Role::Supervisor,
            old(self).snapshot().child == Some(pid), !old(self).snapshot().shutdown_attempted,
        ensures final(self).snapshot() == (Snapshot { stop_attempted: true, ..old(self).snapshot() }),
    ;
    /// A-TEARDOWN: successful poweroff destroys this memory epoch; the parent
    /// cannot restore it or reuse its plaintext pages in a readable new epoch.
    /// Denial leaves all residuals potentially resident and still private.
    fn poweroff(&mut self) -> (disposed: bool)
        requires valid(old(self).snapshot()), old(self).snapshot().nsm,
            old(self).snapshot().forks == 1, !old(self).snapshot().shutdown_attempted,
            old(self).snapshot().role != Role::Worker,
            old(self).snapshot().child is None || old(self).snapshot().stop_attempted,
        ensures final(self).snapshot() == (Snapshot { shutdown_attempted: true,
            disposed, residuals_possible: if disposed { false } else { old(self).snapshot().residuals_possible },
            ..old(self).snapshot() }),
    ;
    /// A-PARK: scheduler waits/spurious wakes preserve process and memory
    /// protection. A still-live child remains in the same protected epoch.
    fn park(&mut self)
        requires valid(old(self).snapshot()), old(self).snapshot().shutdown_attempted,
            !old(self).snapshot().disposed,
        ensures final(self).snapshot() == (Snapshot { parks: old(self).snapshot().parks + 1,
            ..old(self).snapshot() }),
    ;
}

/// Finite-prefix safety, deliberately no liveness/termination assertion. Even
/// arbitrary spurious wakeups can only park again; no fork/session path exists.
#[verifier::exec_allows_no_decreases_clause]
pub fn park_forever<P: Platform>(platform: &mut P) -> !
    requires valid(old(platform).snapshot()), old(platform).snapshot().shutdown_attempted,
        !old(platform).snapshot().disposed,
{
    loop
        invariant valid(platform.snapshot()), platform.snapshot().shutdown_attempted,
            !platform.snapshot().disposed,
            platform.snapshot().forks == old(platform).snapshot().forks,
            platform.snapshot().sessions == old(platform).snapshot().sessions,
            platform.snapshot().residuals_possible == old(platform).snapshot().residuals_possible,
            platform.snapshot().private_memory == old(platform).snapshot().private_memory,
    {
        platform.park();
    }
}

pub fn shutdown<P: Platform>(platform: &mut P) -> (status: u8)
    requires valid(old(platform).snapshot()), old(platform).snapshot().nsm,
        old(platform).snapshot().forks == 1, !old(platform).snapshot().shutdown_attempted,
        old(platform).snapshot().role != Role::Worker,
        old(platform).snapshot().child is None || old(platform).snapshot().stop_attempted,
    ensures valid(final(platform).snapshot()), final(platform).snapshot().disposed,
        !final(platform).snapshot().residuals_possible,
        final(platform).snapshot().forks == old(platform).snapshot().forks,
        final(platform).snapshot().sessions == old(platform).snapshot().sessions,
{
    if platform.poweroff() { return 0; }
    park_forever(platform)
}

/// Production startup and supervisor/worker control flow. The only ordinary
/// returns are pre-secret failure, child exit, or completed physical teardown.
/// The thin main immediately exits with this status; denied shutdown never
/// returns to main/init. A-BOOT permits one invocation per fresh enclave epoch.
#[verifier::exec_allows_no_decreases_clause]
pub fn execute<P: Platform>(platform: &mut P) -> (status: u8)
    requires fresh(old(platform).snapshot()),
    ensures valid(final(platform).snapshot()),
        final(platform).snapshot().role == Role::Supervisor
            || final(platform).snapshot().role == Role::ForkFailed ==> final(platform).snapshot().disposed,
        final(platform).snapshot().sessions <= 1, final(platform).snapshot().forks <= 1,
{
    if !platform.harden() { return 1; }
    if !platform.probe_nsm() { return 1; }
    match platform.fork_once() {
        Fork::Worker => {
            if !platform.protect_child() { return 1; }
            if platform.session() { 0 } else { 1 }
        },
        Fork::Supervisor(pid) => {
            loop
                invariant_except_break platform.snapshot().child == Some(pid),
                invariant valid(platform.snapshot()), platform.snapshot().role == Role::Supervisor,
                    !platform.snapshot().shutdown_attempted,
                    platform.snapshot().forks == 1, platform.snapshot().sessions == 0,
                ensures platform.snapshot().child is None || platform.snapshot().stop_attempted,
            {
                match platform.wait_worker(pid) {
                    Wait::Interrupted => {},
                    Wait::Finished => break,
                    Wait::Failed => { platform.request_worker_stop(pid); break; },
                }
            }
            shutdown(platform)
        },
        Fork::Failed => shutdown(platform),
    }
}

/// A-FORK identifies these as the only two continuations of the one successful
/// pre-secret fork. Neither supervisor history nor child residual memory may
/// be treated as a new service lifetime (A-BOOT / no snapshot-restore).
pub proof fn one_worker_one_session(supervisor: Snapshot, worker: Snapshot)
    requires valid(supervisor), valid(worker), supervisor.role == Role::Supervisor,
        worker.role == Role::Worker,
    ensures supervisor.sessions + worker.sessions <= 1,
{}

/// Parked residuals are not asserted erased. This separates the live-resident
/// confidentiality conclusion from the teardown disposal conclusion.
pub proof fn residual_dichotomy(s: Snapshot)
    requires valid(s), s.shutdown_attempted,
    ensures s.disposed ==> !s.residuals_possible,
        !s.disposed && s.residuals_possible ==> s.private_memory && s.hardened && s.nsm,
{}
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use std::{collections::VecDeque, panic::{catch_unwind, AssertUnwindSafe}, vec, vec::Vec};

    // These exercise the production controller without NSM, fork, signals or
    // reboot. Park raises a fixture panic only after several spurious wakes.
    struct Mock {
        events: Vec<&'static str>,
        harden_ok: bool,
        probe_ok: bool,
        branch: Option<Fork>,
        protect_ok: bool,
        session_ok: bool,
        waits: VecDeque<Wait>,
        poweroff_ok: bool,
        parks: usize,
    }
    impl Mock {
        fn new(branch: Fork) -> Self {
            Self { events: Vec::new(), harden_ok: true, probe_ok: true,
                branch: Some(branch), protect_ok: true, session_ok: true,
                waits: VecDeque::new(), poweroff_ok: true, parks: 0 }
        }
    }
    impl Platform for Mock {
        fn harden(&mut self) -> bool { self.events.push("harden"); self.harden_ok }
        fn probe_nsm(&mut self) -> bool { self.events.push("probe"); self.probe_ok }
        fn fork_once(&mut self) -> Fork { self.events.push("fork"); self.branch.take().unwrap() }
        fn protect_child(&mut self) -> bool { self.events.push("protect"); self.protect_ok }
        fn session(&mut self) -> bool { self.events.push("session"); self.session_ok }
        fn wait_worker(&mut self, pid: u32) -> Wait {
            assert_eq!(pid, 17);
            self.events.push("wait"); self.waits.pop_front().unwrap()
        }
        fn request_worker_stop(&mut self, pid: u32) {
            assert_eq!(pid, 17);
            // Deliberately do not mark the worker dead: a signal can fail.
            self.events.push("stop");
        }
        fn poweroff(&mut self) -> bool { self.events.push("poweroff"); self.poweroff_ok }
        fn park(&mut self) {
            self.events.push("park"); self.parks += 1;
            if self.parks == 3 { panic!("fixture ends the infinite park loop"); }
        }
    }

    #[test]
    fn hardening_and_probe_fail_before_fork_or_session() {
        let mut hardening = Mock::new(Fork::Worker);
        hardening.harden_ok = false;
        assert_eq!(execute(&mut hardening), 1);
        assert_eq!(hardening.events, vec!["harden"]);
        let mut probe = Mock::new(Fork::Worker);
        probe.probe_ok = false;
        assert_eq!(execute(&mut probe), 1);
        assert_eq!(probe.events, vec!["harden", "probe"]);
    }

    #[test]
    fn worker_protection_failure_never_enters_session() {
        let mut worker = Mock::new(Fork::Worker);
        worker.protect_ok = false;
        assert_eq!(execute(&mut worker), 1);
        assert_eq!(worker.events, vec!["harden", "probe", "fork", "protect"]);
    }

    #[test]
    fn worker_enters_exactly_one_session_for_success_or_error() {
        for successful in [true, false] {
            let mut worker = Mock::new(Fork::Worker);
            worker.session_ok = successful;
            assert_eq!(execute(&mut worker), if successful { 0 } else { 1 });
            assert_eq!(worker.events, vec!["harden", "probe", "fork", "protect", "session"]);
        }
    }

    #[test]
    fn interrupted_waits_target_only_the_existing_worker() {
        let mut supervisor = Mock::new(Fork::Supervisor(17));
        supervisor.waits = [Wait::Interrupted, Wait::Interrupted, Wait::Finished].into();
        assert_eq!(execute(&mut supervisor), 0);
        assert_eq!(supervisor.events, vec!["harden", "probe", "fork", "wait", "wait", "wait", "poweroff"]);
    }

    #[test]
    fn any_observed_worker_exit_powers_off_without_respawn() {
        // The real wait adapter deliberately ignores exit status: normal exit,
        // abort/OOM, and SIGKILL all select exactly this Finished continuation.
        let mut supervisor = Mock::new(Fork::Supervisor(17));
        supervisor.waits = [Wait::Finished].into();
        assert_eq!(execute(&mut supervisor), 0);
        assert_eq!(supervisor.events, vec!["harden", "probe", "fork", "wait", "poweroff"]);
    }

    #[test]
    fn failed_wait_and_failed_shutdown_park_even_if_worker_may_live() {
        let mut supervisor = Mock::new(Fork::Supervisor(17));
        supervisor.waits = [Wait::Failed].into();
        supervisor.poweroff_ok = false;
        assert!(catch_unwind(AssertUnwindSafe(|| execute(&mut supervisor))).is_err());
        assert_eq!(supervisor.events,
            vec!["harden", "probe", "fork", "wait", "stop", "poweroff", "park", "park", "park"]);
    }

    #[test]
    fn fork_failure_has_no_retry_and_no_wait() {
        let mut supervisor = Mock::new(Fork::Failed);
        assert_eq!(execute(&mut supervisor), 0);
        assert_eq!(supervisor.events, vec!["harden", "probe", "fork", "poweroff"]);
    }
}
