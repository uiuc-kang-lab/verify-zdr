# Linux bootstrap and inherited descriptors

On both bound service ELFs, a successful return from
`LinuxPlatform::harden` leaves descriptors 0, 1 and 2 attached to the
`/dev/null` opened by the service. Every inherited descriptor above 2 has
been closed. If the extra close reports failure while leaving its object
open, the only possible fourth descriptor is the service’s own null device.
This holds even when the original process starts with one or more closed
standard descriptors. It applies at bootstrap, before the controller probes
the NSM or creates a worker.

## Argument and return checks

[The machine checker](check_hardening.py) binds the complete original and
framed service ELFs, their linked ARM64 function ranges, the read-only
`/dev/null` string and the registered error-hook pointer. It follows the
actual service at `0xb0c890`. On the normally supported Linux syscall paths
it verifies these arguments and branch decisions.

| Operation | Effect on a successful bootstrap |
| --- | --- |
| `prlimit64`, `prctl` | Zero both core-size limits, then set dumpability to zero. |
| `rt_sigaction` | Set SIGCHLD to SIG_DFL with an empty kernel mask. The actual eight-byte memcpy and the musl restorer are included. SA_NOCLDWAIT is clear. |
| `close_range` | Close every occupied descriptor in the inclusive interval 3 through UINT_MAX with zero flags. |
| `openat` | Open the linked null path read/write with close-on-exec. The subsequent F_SETFD preserves the open result. Both ordinary musl cancellation routes reach the Linux trap with those arguments. |
| `dup2` | Redirect 0, then 1, then 2 from the same newly opened descriptor. The same-descriptor case uses F_GETFD. Separate-source dup3 retries EBUSY with the same arguments. |
| `close` | When the source descriptor exceeds 2, attempt to close it. The result does not change the public success value. On a dup failure, the cleanup returns false. |

The checker also covers early failures, both Rust errno-hook branches,
ordinary libc error normalization, and the saved general-purpose registers,
stack and link on return from the service. Each normal control-path check
has a satisfiable reachability query and an unsatisfiable counterexample
query for its stated property. Thirteen one-instruction substitutions per
ELF produce counterexamples to their named properties.

[The strict Verus theorem](fds.rs) quantifies over every incoming table of
Linux descriptors, every fresh descriptor chosen by the successful open, and
both possible final-close outcomes. It applies the range, source and three
destination values checked at the binary call boundaries to Linux descriptor
map semantics. Three source mutations break the theorem.

## Linux guest evidence

Each original binary ran in 11 disposable QEMU processes with inherited
output pipes duplicated to 47 and 48, and with SIGCHLD initially configured
to ignore children and suppress zombies. All eight combinations of initially
closed standard descriptors succeed. The harness uses fstat to identify
character device 1:3 on each resulting stream, checks EOF and absorbed output,
and queries the resulting signal action, core limits and dumpability. The
three forced errors cover EMFILE at open and EBADF at each of the later
dup targets. For the EBADF cases it checks the already-redirected prefix and
the original pipe at the failing target. All 22 processes return the expected
result with no external output. [Fixture](harden_fixture.S) · [Evidence](hardening-evidence.json)

## Replay and assumptions

With both ELF files, Capstone, Z3, Verus, QEMU, Clang and LLD available:

```sh
python3 proof/native-lifecycle/check_hardening.py "$ORIGINAL_ELF" --solver "$Z3" --verus "$VERUS" --controls
python3 proof/native-lifecycle/check_hardening.py "$FRAMED_ELF" --solver "$Z3" --verus "$VERUS" --controls
python3 proof/native-lifecycle/harden_vectors.py "$ORIGINAL_ELF" "$FRAMED_ELF" --qemu "$QEMU" --clang "$CLANG" --lld "$LLD"
```

The static transfer proof uses the decoded instruction semantics, Z3, the
AAPCS64 ABI, valid private stack/TLS mappings and ordinary returning library
calls. The normal kernel route assumes Linux implements prlimit64. The legacy
ENOSYS fallback in setrlimit, asynchronous cancellation/abort internals,
nonreturning callbacks and the guest kernel implementation are outside these
native transfer claims. The descriptor theorem assumes Linux syscall
semantics, a genuine null device at the measured path, and exclusive control
of the table during bootstrap. Kernel or hypervisor observers, subsequent
worker operations, protected memory until disposal and actual release
qualification retain their own obligations in the
[security experiment](../../assurance/security-experiment.md).

## The controller reaches the first NSM call exactly on hardening success

A second check begins at the controller’s entry at `0xb0be7c`, crosses its
actual call into `harden`, and returns through the real link into the caller.
It follows both compiled functions in the same register and stack state, with
the caller’s 64-byte frame above the 208-byte hardening frame. The result
identifies exactly which ordinary kernel and libc outcomes permit the first NSM
call. On every other ordinary outcome the controller returns status 1, restores
the original registers and stack, and leaves its platform object unchanged.

The symbolic execution enumerates every branch before either endpoint. Both
service ELFs have two feasible routes into the NSM call and 22 feasible early
returns, including both errno-hook states. The argument, return-link and status
checks apply at each feasible endpoint. The independent equivalence checks
cover every assignment of the modeled call results, including an arbitrary
result from closing the extra null descriptor. A reversed controller guard or
wrong success value inside harden produces a counterexample. The [machine
checker](check_bootstrap.py) and [receipt](bootstrap-evidence.json) bind both
predecessor proofs to the same service ELF, linked hardening symbol, source
and program counters.

On a Linux machine without an NSM, each whole service executable exits with
status 1. Four additional fixtures per image run the original controller,
hardening function and NSM-open code. A sentinel in the initially inactive
descriptor slot distinguishes reaching the real failed NSM open from an early
hardening return. The open failure and both dup failures leave the sentinel
untouched. The successful hardening case replaces it with the NSM error tag’s
payload. All four close the inherited high descriptor and produce no output.

```sh
python3 proof/native-lifecycle/check_bootstrap.py "$ORIGINAL_ELF" "$FRAMED_ELF" --solver "$Z3" --controls
python3 proof/native-lifecycle/bootstrap_vectors.py "$ORIGINAL_ELF" "$FRAMED_ELF" --qemu "$QEMU" --clang "$CLANG" --lld "$LLD"
```

The composed theorem covers finite ordinary returns and the first NSM call.
The libc and device contracts, including Linux enforcement of the descriptor
operations, have the scope stated above. The [controller proof](../machine/lifecycle/README.md)
covers the later fork, worker and supervisor branches.
