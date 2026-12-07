# One worker per protected epoch on the two linked ARM64 services

A worker can enter the protocol once after the device probe and parent guard succeed. A supervisor can wait for its child, attempt to stop it, request poweroff and park. Once either supervisor poweroff call returns, every normal wake leads back to the same park. This remains true if the kernel reports success from poweroff, denies the stop signal, or interrupts the wait arbitrarily many times. The result covers one invocation of the measured bootstrap. It connects the executable to the source controller's finite-prefix safety result. [Checked source](../../../tee/boundary/src/lifecycle.rs) · [Security experiment](../../../assurance/security-experiment.md)

| Service ELF | SHA-256 |
|---|---|
| Original static candidate | `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` |
| Framed service candidate | `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded` |

Both ELFs contain the same 388 bytes of `lifecycle::execute::<LinuxPlatform>` at `0xb0be7c`, SHA-256 `a42b037d50ffdc0a2132052953c026c5f2bf4c832c6356fae778d63b7107d135`. The checker selects each complete ELF separately and reads the instructions at their linked executable addresses. The receipt includes all 24 symbol identities and the 3 Rust source hashes. The opt-in cleared-head candidate has a different ELF identity. [Machine receipt](receipt.json)

## Native control and teardown

| Path | What the machine check establishes |
|---|---|
| Bootstrap | Rust main initializes the platform with no NSM handle and calls the controller once. A false hardening result or failed open returns status 1. The successful constructor path crosses the NSM request call and supplies the opened descriptor. The controller saves `getpid()` and calls `fork()` once. Inside musl, the two alternative `_Fork` call sites are mutually exclusive on every local path to return. The AArch64 clone site uses syscall 220, `SIGCHLD` and a null child stack. |
| Worker | A zero fork result calls `prctl(1, 9, 0, 0, 0)` and requires a zero result followed by `getppid() == saved_parent`. Only that branch passes the inherited NSM handle to the single session call. The controller returns 0 for session success and 1 for failure, restores the incoming stack and callee-saved registers, and main passes that status to process exit. The linked exit chain reaches `exit_group` (94), then loops on `exit` (93) if the syscalls return. Runtime cleanup and termination remain conditional on their callees and the kernel. |
| Session | Within `LinuxPlatform::session`, the native bind, accept and static protocol calls at `0xb0d178`, `0xb0d1f0` and `0xb0d37c` occur in that order at most once. Every ordinary return following a successful protocol result crosses decoder reset/drop, workspace drop, stream close, authenticated artifact drop, another file close and NSM drop. The caller check establishes the calls. It makes no claim that a close succeeds or that these calls erase all machine copies. |
| Supervisor | A nonzero fork result removes the inherited NSM handle and calls its drop routine. A negative result goes directly to poweroff. A positive PID reaches `waitpid(child, NULL, 0)`, with musl selecting `wait4` (260) at its cancellation-aware syscall boundary. The same PID comes back to every retry. An exact child result goes directly to poweroff. A negative return with `errno == EINTR` (4) retries, on both Rust errno-hook initialization routes. Every other result attempts `kill(child, SIGKILL)` once. Any returning kill result proceeds to poweroff. A failed wait/kill can leave a live child in the same epoch. |
| Returning poweroff | Both paths request command `0x4321fedc` through the linked reboot wrapper (syscall 142 with the Linux magic constants). At `0xb0bf90` and `0xb0bff8`, the respective park loops have one normal successor after every returning park. Neither loop returns to main or forks another worker. |

## Proof and fixture coverage

The checker symbolically executes the decoded controller instructions using cvc5 bit-vectors. It models callee-saved state, caller-saved clobbers, flags, stack slots and the platform object. Its input values include arbitrary 32-bit PIDs, wait returns and errno values, status Booleans and the mutable Rust hook pointer. The ELF check binds the hook-slot pointer to its GNU_RELRO entry. For each reachable outcome the solver checks both directions between the machine path condition and its source case, plus the arguments, status and preserved state. Entry has seven outcomes. One arbitrary positive-PID wait iteration has three outcomes across six internal paths. The retry restores the same loop invariant. The two poweroff and two park proofs close independently at their loop headers. This yields safety for arbitrary finite prefixes, including prefixes of executions that block forever.

Worker, libc and runtime landmarks use exact linked instructions and conservative local control-flow reachability. Ordinary calls may terminate early or return to their next instruction. The bounds-failure path in the worker always reaches Rust's nonreturning panic formatter. The sole indirect worker call is an error destructor. The check allows normal returns from that destructor under the same ABI and no-reentry contract as the other callees.

Thirteen public QEMU schedules per CPU per ELF exercise the actual, unmodified controller bytes (52 runs total). The synthetic guest contains scripted call stubs at the original callee addresses and the expected GOT slot. Only its own exit syscall exists in its executable segment. The fixture checks the observed call order, selected arguments, return values and three consecutive park calls. Finite fixtures complement the inductive retry and park proofs. Twelve machine mutations per image are rejected at the corresponding proof obligations, including changes to either EINTR branch, the PID, parent guard, signal, reboot command, wake target, repeated accept and skipped workspace drop. The separate production Verus run passed seven obligations and rejected all sixteen source mutations.

## Remaining assumptions

The vendor/client deployment must establish a fresh single-threaded bootstrap, the actual effective hardening and NSM identity, correct PID and fork semantics, a trustworthy guest kernel and protected enclave memory. The symbol checks establish the guest's requests to those interfaces. Kernel handling of syscalls, Rust/Linux library behavior outside the checked regions, the ABI and valid nonaliasing private stack, object, TLS and image storage are premises. The callback and runtime must neither re-enter the controller nor create another service, corrupt its frame, or restore a snapshot. The local worker graph verifies its own direct call sites under those premises. The native checks rely on the selected ELF loader, Capstone's decoder, the modeled AArch64 instruction subset and cvc5.

While a worker is live, dead or unscheduled, register, stack, heap and freed-page residuals may persist. A denied poweroff can keep the supervisor parked indefinitely. Inaccessibility during that epoch, eventual teardown if required, and protection against restart, page reuse, or rollback depend on the measured guest configuration and Nitro. Erasure following successful physical disposal remains a hardware obligation. Deployment measurement, physical disposal and operator approval require their own evidence. [Nitro acceptance procedure](../../../tee/nitro/LIFECYCLE.md#validation-and-acceptance)

## Reproduction

With Capstone 5.0.6, cvc5 1.4.2, an AArch64-capable Clang, LLD and QEMU user mode available, run these commands from the repo root. The recorded fixture used Debian Clang 19.1.7, LLD 23.1.5 and QEMU 10.0.13.

```sh
python3 proof/machine/lifecycle/check.py \
  --original "$ORIGINAL_SERVICE" --framed "$FRAMED_SERVICE" \
  --clang clang --lld ld.lld --qemu qemu-aarch64 --output lifecycle-receipt.json
python3 tee/boundary/check-lifecycle-proofs.py
```

The program prints a JSON receipt when `--output` is omitted. The byte identity of the separately linked test guest can vary with compiler and linker versions. Both service ELF identities and the linked proof obligations are fixed.
