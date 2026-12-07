# One-request enclave lifecycle

The security claim is **containment for one request in one enclave lifetime**,
with best-effort explicit wiping of owned software buffers. It is not a claim
that Rust, Snow, NSM, OpenSSL, the compiler, or hardware erase every copy of a
secret. The [current-request composition proof](../../docs/service-composition.md)
covers successful response content under explicit premises. The executable
controller proves lifecycle ordering and finite-prefix confinement under the
explicit OS/Nitro contracts below. Timing, metadata, physical memory isolation
and teardown are not independently proved by the software verifier.

## Executable lifecycle

`src/bin/service.rs` installs a silent panic hook and invokes the actual checked
[`lifecycle::execute`](../boundary/src/lifecycle.rs) controller. Its small
`LinuxPlatform` adapter disables core dumps and dumpability, resets `SIGCHLD` to
`SIG_DFL` without `SA_NOCLDWAIT`, closes every inherited descriptor above 2 with
`close_range`, and redirects descriptors 0–2 to `/dev/null`. Failure exits before
loading any model, creating any key, or receiving any request. This prevents
dependency or allocator abort messages from reaching the boot console through
inherited stdout/stderr, and removes other inherited output descriptors.
The measured guest kernel must support `close_range`; unsupported kernels fail
closed before the NSM probe. Resetting `SIGCHLD` prevents inherited auto-reaping
from invalidating ownership of the child PID used by wait and stop operations.

A successful `/dev/nsm` open and `DescribeNSM` ioctl are required before the
program can reach its guest-poweroff function. A pathname alone is insufficient.
No random bytes are requested by this probe. On an ordinary host without a real
NSM device the program exits; local tests do not execute guest poweroff at all.

The measured executable then forks **exactly once, before secrets exist**:

1. The supervisor has performed only process hardening and `DescribeNSM`.
   It has not loaded the model, created the vsock listener, called `GetRandom`,
   created a Noise handshake, or received plaintext. The process is still
   single-threaded. This is the only permitted fork; live sessions are never
   forked, snapshotted, or resumed.
2. The child installs `PR_SET_PDEATHSIG(SIGKILL)` and checks its parent PID again
   to close the installation race. Only this child enters `run`, verifies the
   artifacts, accepts once, closes the listener, and runs the single-use protocol.
3. The supervisor drops its NSM descriptor and blocks in `waitpid` for that exact
   child. Only `EINTR` retries the wait. No result retries the fork or service.
   A wait failure requests `SIGKILL` for that child before shutdown. Neither a
   successful signal request nor a failure is taken as evidence that the child
   has died; residual memory and even a still-live worker remain confined.
4. Normal return, protocol failure, child panic-abort, allocator abort, and a
   fatal child signal all lead to supervisor teardown. A fork or wait error also
   leads there. The supervisor requests guest poweroff; if the kernel refuses,
   it parks permanently without returning to bootstrap or creating a new worker.

The supervisor contains no channel keys or request state. Worker aborts bypass
Rust destructors, but do not bypass the supervisor's checked shutdown path. This
does **not** prove that a killed supervisor executes a shutdown syscall or enters
the park loop. Supervisor destruction, kernel failure, and whole-guest OOM can
instead leave an externally stopped protected epoch. `PDEATHSIG` prevents the
worker from surviving supervisor death under the Linux contract. The measured
kernel/bootstrap must prohibit restarting the service in that epoch; Nitro/guest
OS isolation must continue protecting all residual pages until actual teardown.

A malicious parent can delay delivery indefinitely and can keep a guest alive.
Confidentiality must hold while it remains alive; eventual termination is not a
prerequisite for protecting a still-confined key. The honest parent launcher is
availability housekeeping and is not the privacy enforcement mechanism.

## Checked controller and named assumptions

The production `main` calls `lifecycle::execute` once and immediately exits with
its result. The verified body itself invokes hardening, the probe, the only fork,
child protection, the only session callback, exact-child wait/stop, poweroff and
the permanent park loop. It is not a second state-machine implementation checked
instead of the production driver. The ghost `Snapshot` records primitive effects
and disappears from the compiled service. No runtime caller supplies a security
boolean or a fabricated lifecycle snapshot.

The proofs establish at most one fork attempt per controller, at most one session
in the worker continuation and none in the supervisor, protection before session
entry, no restart on every ordinary failure, and an absorbing park loop. The
`one_worker_one_session` lemma composes the two verified continuations under
Linux's one-child fork semantics. `residual_dichotomy` separates resident/private
memory from disposed memory; worker exit and software wiping never imply full
erasure. The postconditions are finite-prefix safety statements. Waiting can be
interrupted forever, I/O can stall, and parking is deliberately nonterminating;
`exec_allows_no_decreases_clause` declares these liveness limits without admitting
any functional proof obligation.

For the original and framed ARM64 executables, the native bootstrap checks
connect a true hardening return to the Linux calls that disable core dumps,
restore SIGCHLD, close inherited descriptors and redirect the standard streams.
A strict descriptor-map theorem covers every initial arrangement, including
closed standard streams. [Native bootstrap proof and Linux assumptions](../../proof/native-lifecycle/HARDENING.md)

The following primitive contracts remain trusted and conditional. Verus checks
the caller's ordering and arguments; it does not verify libc, Linux, Nitro, or
Rust process startup.

| Named contract | Exact adapter/target obligation |
| --- | --- |
| A-BOOT | One fresh controller per newly measured enclave memory epoch; no service restart, process checkpoint restore, memory snapshot clone, rollback, or reuse of an old epoch. Startup has no application secrets. A paused live process may resume its existing continuation, not a reset controller. |
| A-LINUX-HARDEN | Successful `setrlimit`, `prctl`, `sigaction`, `close_range`, `open` and `dup2` have their specified effects; errors are reported. No threads, secret state, or other child reaper exists before the fork. |
| A-NITRO-PRIVATE / A-GUEST-OS | The genuine NSM device and measured guest identify the protected epoch. Host/other-enclave readers cannot access its memory, including freed pages and compiler spills. The trusted guest has no swap/export/debugger path, preserves hardening, and keeps those properties across signals, aborts, allocation failure and scheduler stalls. `DescribeNSM` itself requests no entropy. |
| A-FORK | One successful `fork` creates exactly one child continuing at the return site; failure creates none. Only pre-secret pages are duplicated. |
| A-PDEATH | Successful `PR_SET_PDEATHSIG(SIGKILL)` plus the parent-ID recheck kills the child if its supervisor disappears, including the installation race. |
| A-SESSION-FRAME | The mapped `run(nsm)` callback neither forks nor changes process protection nor restores/restarts a service. It makes one accept and one protocol call. Its plaintext/output authorization is established separately by protocol and producer proofs; the lifecycle contract does not assume that conclusion. |
| A-WAIT | `waitpid` observes the exact unreaped child. Reset `SIGCHLD` and absence of other reapers preserve PID ownership. All observed child exits, regardless of status, map to `Finished`; other errors remain failures. `kill` is only a stop request. |
| A-PARK | `thread::park` and spurious wakes preserve memory protection and do not reinitialize service state. A potentially live worker remains within the same protected epoch. |
| A-TEARDOWN | Actual successful guest teardown destroys the protected epoch and prevents its residual plaintext/key pages becoming readable in a new epoch. Software cannot establish this hardware property. Every returned reboot result is treated as denial and parks forever. |

A malicious host can deny progress indefinitely. The confinement statement does
not require successful poweroff, successful `kill`, eventual delivery of a
request, or eventual return from a wait. It does require the stated memory and
bootstrap assumptions to remain true while the epoch exists. If those are false,
the software proof does not repair them. Arbitrary I/O from compromised native
code is also outside these syscall contracts and requires the separately stated
trusted-code/observable-channel boundary.

## Secret inventory and remaining assumptions

| Material | Local handling | Remaining dependency |
| --- | --- | --- |
| Client prompt | One allocation of `MAX_INPUT + 1` bytes before reading; no growth after plaintext arrives; oversize input fails at the first extra byte; read error drops the zeroizing allocation | Trusted client OS/input source, compiler and allocator |
| Client stdio copies | Unbuffered `File` handles cloned from the original stdin/stdout descriptors (preserving offsets, append mode and sockets); avoid global Rust `Stdin`/`Stdout` buffers; prompt/body explicitly dropped when no longer needed | Trusted client descriptors and authorized plaintext output |
| Decoded NSM entropy | Each returned random vector is zeroized; any request failure clears the entire destination, including previously supplied chunks; failed device handle is never used again | NSM driver and device correctness |
| Raw NSM response | The narrowly patched 0.4.0 driver uses a fixed zeroizing heap allocation for the 12 KiB CBOR response; wiped on normal/error return | Abort and compiler-generated temporaries still require containment |
| Noise key material | Channel-owned keys plus the local Snow patch's retained private/cipher/chaining keys and explicit HMAC/HKDF/DH staging are zeroized on normal drop | Primitive internals, compiler copies and abort paths remain outside complete erasure; see [the erasure inventory](../ERASURE.md) |
| Request/output buffers | Existing bounded zeroizing channel allocations, private inference ownership, explicit designated state reset | Other inference/tokenizer/runtime copies remain separately audited/proved |
| Registers, stack spills, allocator/runtime state | No dumps; one worker and one request; no reuse | Compiler/runtime and protected enclave memory until hardware teardown |

The upstream NSM response-buffer gap was confirmed by inspection of 0.4.0
`src/driver/mod.rs`, `nsm_process_request`. Wiping only the decoded vector did not
repair it. The local fix in `../vendor/aws-nitro-enclaves-nsm-api` preserves the
upstream API and ioctl implementation and changes only response-buffer ownership
and cleanup, with source checksums and exact patch notes recorded alongside it.
This closes that identified copy; it does not turn the lifecycle into a complete
erasure guarantee. The local Snow patch closes its identified managed-key gaps;
primitive internals and compiler/runtime copies remain separate obligations in
[the erasure inventory](../ERASURE.md) and
[stronger assurance plan](../../docs/formal-assurance-plan.md).

These assumptions are admissible only for the stated target: the parent OS and
network are untrusted, while the measured guest kernel/bootstrap, AWS Nitro and
its attestation authority, reviewed executable, crypto/NSM dependencies, client,
compiler/runtime, and approval-policy distribution are trusted. Timing, lengths,
memory access patterns and availability remain outside the claim. Memory bugs in
trusted code and compromised guest-kernel/Nitro components are not repaired by
the one-request policy.

## Validation and acceptance

The lifecycle module verifies with `--no-cheating`; the dedicated
`tee/boundary/check-lifecycle-proofs.py` mutates the actual controller and requires
semantic rejection of skipped hardening/probe/child protection, repeat fork or
session, wrong child IDs, skipped stop, and a return/restart from the park path.
Syntax/type errors, solver resource failures and timeouts receive no credit.
Native tests invoke only a mock platform: they cover pre-secret failure, one
worker entry, `EINTR` on the same child, any observed child exit, fork failure,
failed wait with a possibly live worker, denied poweroff and spurious park wakes.
Client tests separately exercise full-size/fragmented/interrupted prompt reads
without reallocation, oversize and partial-read failure, and descriptor
offset/append semantics.
Linux-only unit tests inject NSM responses to exercise
partial entropy failure, empty entropy and exact chunk copying. None of these
tests invokes `reboot`, `/dev/nsm`, or the real service entry point.

The [linked ARM64 lifecycle check](../../proof/machine/lifecycle/README.md) covers
both the original and framed service ELFs. It verifies the guarded one-worker
call, same-PID EINTR retries, stop/poweroff requests and permanent park after
any returning poweroff. It also checks the native worker's bind, accept,
protocol and normal cleanup call sites. Hardware disposal and bootstrap
no-restart remain deployment obligations.

For a candidate using the recorded ARM64 Nitro CLI bootstrap, `--verify-eif-bootstrap` checks the four boot inputs inside the signed EIF, including the exact init executed under the ordinary Linux initial-ramdisk assumptions. A different bootstrap requires its own identification. [Measured boot inputs](../../proof/eif-bootstrap-identity/README.md)

The matched reference PID1 forks once on its ordinary path. After reaping the original child it requests Linux restart even on a zero child status. Its own loop does not relaunch the service. Whether the kernel and Nitro end the same protected epoch is a deployment question. [Reference PID1 control flow](../../proof/nitro-bootstrap-no-restart/README.md)

Static Linux ARM64 and x86-64 release builds were recorded for commit `2f5991e`;
their local evidence is described in [release acceptance](../RELEASE.md). These
builds check compilation/linkage of the Linux-specific syscall integration. The service
must not be executed merely to test a build. The following remain Nitro hardware
acceptance obligations:

- Verify effective dump settings, `SIGCHLD` disposition, `close_range` support,
  absence of extra inherited descriptors, and `/dev/null` descriptors in both
  processes, using a separately measured public-fixture diagnostic build.
- Observe that normal completion, ordinary error, disconnect, worker panic,
  allocator abort and fatal child signals all end the enclave; verify that a
  denied poweroff parks the supervisor without accepting another request.
- Kill the supervisor in a public-fixture diagnostic build; verify worker death
  and that the pinned kernel/bootstrap never restarts the service.
- Inspect the exact EIF bootstrap and kernel OOM policy. Record their identities
  and test supervisor/kernel failure behavior before making a no-restart claim
  for the deployed image.
- Validate real NSM evidence, vsock delivery and teardown against the trusted
  client. Local unit tests establish none of Nitro's physical memory guarantees.

Any diagnostic fault-injection or console build has a different measurement and
must never be approved by the production client policy.
