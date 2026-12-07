# Protected origin child waits

In the enrolled origin executable `f283502893eaf3073a21eb1089b4b47d5cfe2c04ffeace2e8c0fa4ca24eece9b`, acquisition waits for the genuine client at `0x1a3d5a` and then the balanced gate at `0x1a3dc6`. Each calls `Process::wait` at `0x1a1de0` with the same absolute deadline. The second call on the ordinary path follows successful exit of the first child. These are distinct from the later recipient-child wait before completion attestation.

For one successful call let **r** count `try_wait` returns reporting a still-running child. Every such return reaches a successful monotonic clock read, finds positive remaining time and calls sleep for up to five milliseconds. The final poll returns a child status. The caller retires **35 + 42r** instructions from function entry through its return. The 35 consists of 19 instructions through entry to the loop head plus 16 from the final observation through return. The retry body retires 42 instructions from loop head back to loop head, independent of whether the remaining sleep interval is capped.

| Successful calls, summed over client and balanced gate | Counts for a total of R pending observations |
|---|---:|
| Retired instructions inside the two wrappers, including their call instructions | 70 + 42R |
| Calls into `Child::try_wait` | 2 + R |
| Calls into `clock_gettime(CLOCK_MONOTONIC)` | R |
| Calls into `std::thread::sleep` | R |

The binary uses conditional moves for the interval cap. The loop exit depends on when the child status becomes observable. Equality of the public case profile, the configured deadline or the encrypted packet sizes gives no equality of R. A same-instruction claim for the wrapper needs the observed retry count or a deployment mechanism that fixes it. The table excludes instructions in the callees, kernel and vDSO, timeout or error returns, interrupted/failing sleep paths inside the library, and surrounding caller work. The public completion quote does not report R.

The checker disassembles both call sites, resolves the clock and Rust library targets through their ELF relocations, and traverses the successful control-flow paths. Its controls split one retired alignment NOP into two, and change the signed deadline comparison. Both modified ELFs must fail the structural check even when identity checking is bypassed for the negative control. [Checker](check_recipient_process_wait.py) · [Measured source](../../tee/nitro/src/bin/recipient_origin/pipeline.rs)

```sh
python3 proof/v3-oblivious-inference/check_recipient_process_wait.py /path/to/v3-recipient-origin
```

## Blocking pidfd profile

The same checker recognizes executable `89935e03c12bb3f9865f69bbe6b4badb8bc6beecdfb991fe0cc936e92795db62`. The constructor obtains each child's pidfd while the measured process is its sole reaper. The parent retains that descriptor for both the bounded wait and cleanup. `wait_readable` calls `ppoll` on one descriptor and accepts `POLLIN` and `POLLIN|POLLHUP`. The client and gate each have their own pidfd. A successful observation tail-calls `Child::wait` to reap that child.

| Path in the enrolled caller | User instructions |
|---|---:|
| Construct one owned process with a successful pidfd open | 23 |
| One successful `Process::wait` through its tail jump | 16 |
| `wait_readable` succeeds with a positive timeout and an uninterrupted poll | 64 |
| `wait_readable` succeeds on a zero-time final readiness check | 65 |
| Additional interrupted positive-time poll before success | 49 |
| Additional interrupted poll taking the alternate error dispatch | 52 |

For two children, two constructors and two successful waits contribute **206 + Z + 49I + 3A** caller instructions. **Z** counts final zero-time readiness checks, **I** the interrupted poll attempts, and **A** the subset of those attempts that take the alternate error dispatch. An uninterrupted positive-time poll can block throughout the child's remaining lifetime without increasing these instruction counts. The clock sample is refreshed after each interruption. The existing listener also uses `wait_readable`; its invocations are outside this two-child subtotal.

The checker resolves the libc clock, poll and pidfd syscall entries and the final Rust wait target. It counts the callback's calls and tail jump as retired instructions. The callee bodies, clock and kernel behavior, setup/destruction outside the two constructors, and timeout/error exits remain separate. The negative controls split an alignment NOP and change the returned-event mask. Both modified executable bodies fail replay. The binary unit tests cover already-exited, timed-out and reaped children, CLOEXEC ownership, and ready/hangup mask distinctions. A Linux syscall-injection test also interrupted the first poll and observed a subsequent call with less time remaining.

## Through the guest C library and clock provider

For the service-bound profile the combined ledger includes the first constructor, one uninterrupted successful positive-time wait, and all called user-mode instructions through fresh child reaping. It sums two disjoint invocations, from constructor entry through return and from wait entry through return to acquisition. Guest kernel instructions and work between the two invocations are outside the interval. Both children have externally supplied stdin. Rust takes its no-owned-stdin branch. The pidfd used to block in ppoll belongs to the measured origin. The standard library's optional pidfd for reaping is a separate field.

| Fresh reaping route | With a resolved vDSO entry, before the vDSO body | With glibc's successful direct clock syscall |
|---|---:|---:|
| waitpid via wait4 | 321 | 320 |
| waitid on Rust's own pidfd, normal child exit | 375 | 374 |

Both clock and child status syscalls succeed, and the two pthread cancellation points take the ordinary enabled, multithreaded, non-cancelling path. The poll branch accepts both supported ready masks. Child exit codes 0 and 65 follow the same CLD_EXITED table entry in the waitid route. The Linux lifecycle regression exercised wait4. The hardware completion quote records neither which Rust reaping route ran nor the runtime clock state.

The 321 includes 103 constructor and wait caller instructions, 11 for the generic pidfd_open syscall adapter, 22 for ppoll, 24 for Rust Child::wait, 39 for its fresh waitpid path, 11 for libc waitpid/wait4, 11 for clock dispatch, and 50 at each of the two syscall cancellation points. The waitid row replaces 39 and 11 by 37, 57 for decoding the normal exit, and 10 for libc waitid. The syscalls themselves each count once. Per cancellation point, the single-threaded, cancellation-disabled and exiting fast paths cost 19, 21 and 23 respectively. The verifier lets the two calls use distinct classes. A successful zero-time readiness check adds one caller instruction.

The actual guest kernel section hashes to `7b33369dda8028f523f76563f50afe7344fb483b079d7abde997537c807321bd`. Its vDSO proof supplies the clock count for each supported trace. With a stable TSC sample, positive delta and no carry or retries, add **54 plus the live timestamp sequence length** (2, 3 or 4). This yields **377–379** on the wait4 route and **431–433** on the waitid route. The corresponding stable pvclock path adds 82 plus the timestamp sequence length. A successful unsupported-clock fallback inside the vDSO adds 33. The existing vDSO model also accounts for seqlock and pvclock retries, carries and patched timestamp alternatives. The measured loader resolves `__vdso_clock_gettime` into the glibc dispatch slot. Its live contents and the actual timing trace remain deployment inputs. [Verified ledger](recipient_wait_runtime.rs) · [vDSO model](guest_vdso_count.rs)

The runtime checker resolves the versioned ELF imports and Rust calls, follows the glibc syscall and cancellation adapters, decodes Rust's normal-exit jump-table entry and binds the resulting component counts to Verus. Changing the wait syscall number or the exit-dispatch table entry must fail replay. Supply the kernel section from the measured EIF, the libc and loader whose hashes are in its manifest, and the pinned Verus binary. Interrupted/restarted waits, kernel instruction counts, crate/loader initialization, process cleanup, and execution outside these measured functions require separate accounting. [Runtime checker](check_recipient_wait_runtime.py)

```sh
python3 proof/v3-oblivious-inference/check_recipient_wait_runtime.py \
  "$ORIGIN" "$GUEST_LIBC" --loader "$GUEST_LOADER" \
  --bzimage "$EIF_KERNEL" --verus "$ZDR_VERUS"
```
