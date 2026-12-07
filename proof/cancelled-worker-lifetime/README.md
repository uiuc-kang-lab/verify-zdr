# Retired decoder memory when the connected close is cancelled

On both selected ARM64 service executables, the 8,168-byte retired decoder interval retains its close-entry contents through the last thread's call to Linux `exit_group(0)` under the conditions below. The pending cancellation diverts the original connected close before its socket-close syscall. Either ordinary receipt outcome can reach this cut. The process requests status zero even on the earlier protocol-error arm. [Machine receipt](evidence.json) · [Earlier process-status and TLS proof](../worker-cancellation/README.md)

| Snapshot or observation | Result |
| --- | --- |
| At either connected-close call, after workspace destruction | All 8,168 bytes retain those values throughout the checked continuation. |
| From matched receipt decision | The 8,168 bytes include the 88 previously established zeros. |
| From an ordinary failed write/read, short receipt or mismatch | The inherited guarantees are 8,072 bytes including 64 known zeros for 4 KiB allocator pages, 7,880 including 56 for 16 KiB, and 7,688 including 0 for 64 KiB. Available small slots preserve all 8,168 including the 88 known zeros. |
| Through cancellation, finalizers and the exit request | The continuation establishes zero additional erased bytes. An arbitrary byte that entered nonzero remains nonzero at the syscall boundary. |

The inherited bounds require the earlier proof's ordinary provider drop, NSM RNG close, allocator, reset and workspace conditions. In particular, the earlier RNG handle close has already returned ordinarily. A pending cancellation at the **later connected socket close** is an additional per-invocation premise. The checker makes no inference about how often that state arises. [Receipt-decision bounds](../worker-lifetime-continuation/README.md) · [Connected-close sites and stack geometry](../decoder-return-lifetime/README.md)

## Native execution

The checker begins at the original BL for protocol error or success, walks the original stream close and its AIO guard, then follows the cancellation trampoline, thread cleanup, signal masking, list locks, `exit`, the linked finalizer array and stdio finalization. It checks every selected user instruction including call/return targets, memory operand addresses and sizes. It resolves the sole finalizer array entry and covers both values of its once-only guard. AArch64 DMB ISH contributes no user-byte write. Each failed store-exclusive has the architectural failure effect. Its linked retry block restores the registers live at the store and issues no intervening store, allowing arbitrary finite failures before the successful store. The two post-fork lock modes are 0 and −1. [Instruction replay](path.py)

With `S` denoting session SP at the close call, the retired interval is `[S−11016,S−2848)`. The deepest reached stack access is at `S−352`, leaving 2,496 bytes of clearance. The two pre-exit syscalls are `rt_sigprocmask`. The first may write eight saved-mask bytes at `S−192`. The second reads from the same address and supplies a null output pointer. The snapshot proof enumerates user stores plus that kernel output, with arbitrary values. SMT checks that a store preserves an arbitrary byte in the retired interval. The invariant composes across every finite prefix, including a stalled exclusive retry. If the `exit_group(0)` trap returns following the ordinary syscall ABI, the next syscall request is `exit(0)`. [Preservation lemma](preservation.py)

## Runtime and platform conditions

- Both cut sites must carry the connected descriptor and a valid, nonwrapping live stack. The close sees zero active AIO, cancellation enabled and an arbitrary nonzero pending word. TLS describes the sole linked thread with positive TID, detach-state 2, empty registered cleanups, clear dirty TSD bit, and a self link. Stack allocation is separate from the referenced TLS and image storage. The checker also verifies object separation at the bootstrap thread pointer, which the selected libc places inside its data segment.
- The kill lock, thread-list lock, recursion and waiter words start free. The proof allows the two post-fork need-locks states, stable linked fini pointers, arbitrary fini guard, and exclusive-store retries without interfering writers. A continuously failing exclusive store can stop before termination. The kernel follows the ordinary Linux signal-mask ABI. Delivery of an asynchronous user handler or interference with live objects falls outside this result.
- Up to entry to `__stdio_exit`, the replay checks that it has consulted none of the stdio root or stderr-object fields used by the final stage. Reaching `exit_group` additionally requires the open-stream list and stdin/stdout roots to be empty, stderr to be the linked object with negative lock and equal read cursors and equal write cursors. These values or relationships hold in the linked image initially. Runtime stability at cancellation is external.
- Linux recognizing or completing process exit, descriptor disposal by the kernel, host or enclave page reclamation, physical sanitization and restart isolation require separate evidence. The receipt makes no claim that this cancellation occurs during a deployment.

## Conditional supervisor handoff

The lifecycle receipt selects the same service ELF and identical linked `_Exit` bytes. If the kernel terminates this worker and A-WAIT supplies an observation of this exact unreaped child, the service supervisor takes its finished-child branch regardless of status. It requests POWER_OFF and parks permanently if that request returns. Child termination and the exact reap are separate conditions beyond the worker’s syscall entry. Successful teardown plus A-TEARDOWN supplies the external disposition of protected epoch pages. The packaged guest PID 1 has its own child-exit RESTART command and separate measurement/command premises. [Supervisor proof](../machine/lifecycle/README.md) · [A-WAIT and A-TEARDOWN](../../tee/nitro/LIFECYCLE.md) · [Packaged PID 1](../nitro-bootstrap-no-restart/README.md)

## Reproduce

Use the two immutable ELF files selected by the release, Python 3.12, triton-library 1.0.0rc4, Capstone 5.0.6, and Z3 4.16.0. The two native interpretation passes use Triton's Z3 and Bitwuzla backends. No guest runs and no host syscalls from the interpreted binaries are issued.

```sh
python -B proof/cancelled-worker-lifetime/check.py \
  --original "$ORIGINAL" --framed "$FRAMED" --z3 "$Z3" --out /tmp/cancelled-worker-evidence.json
cmp /tmp/cancelled-worker-evidence.json proof/cancelled-worker-lifetime/evidence.json
```

The source root defaults to the repository containing the article. An isolated sparse worktree may supply the separately pinned modules with `--source-root`. Four per-image instruction mutations reject a changed exit status, an incorrect kernel output length, an omitted finalizer walk and a missing exclusive retry. Two SMT controls admit a surviving nonzero byte and a write when the claimed interval is extended into live stack. [Checker and input pins](check.py)
