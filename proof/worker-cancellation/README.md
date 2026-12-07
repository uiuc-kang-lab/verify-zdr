# Worker cancellation at the connected close

The selected ARM64 worker has a startup checkpoint with a clear cancellation word and a child-fork checkpoint that preserves the inherited word. If cancellation is enabled and already pending at the later connected close, the native close path reaches `pthread_exit(PTHREAD_CANCELED)` before issuing a socket-close syscall. Under the sole-thread exit conditions below, the worker then requests **process status zero**. An observer that receives that status still needs separate evidence for an ordinary close return, peer EOF or completed receipt. [Machine and Verus results](evidence.json)

| Boundary | Result on both selected service images |
| --- | --- |
| Initial thread | From the linked TLS initializer called by libc, 256 instructions select the image’s static area, copy the 48-byte TLS template to `0xbc2240`, install `TPIDR_EL0 = 0xbc2230` and return with the cancellation word and both flag bytes zero. The thread-list links point to the sole thread at `0xbc2168` and its detach state is 2. The replay checks the ELF program headers, initialized data and segment zero-fill. The selected image, normal initial loader state and valid indexed auxiliary vector are premises. |
| Worker origin | From the controller’s actual `fork` call at `0xb0bef0`, the qualified single-thread libc paths enter `_Fork`, request `clone(SIGCHLD, 0)`, take the kernel's child result, and enter the worker branch at `0xb0bf98`. Native `__post_Fork` writes the two thread-list links to self, updates the TID and clears the sibling count. An arbitrary inherited 32-bit cancellation word and its disable byte survive. Both a zero and a negative libc locking flag are covered, with the no-active-AIO table and ordinary lock and signal-mask helper contracts. |
| Pending close | The ordinary session's two cleanup arms both reset the decoder and destroy its workspace before passing the original accepted FD to close. After its AIO hook returns that FD, 38 instructions test the enabled state and nonzero pending word, branch to `__cancel` and call `pthread_exit(-1)` with no SVC on this interval. The enabled byte remains stable for this execution. A separate cut covers all combinations of the bytes re-read by `__cancel`; a disabled state with zero type can return through close with `-1` and TLS errno `ECANCELED`. Reachability of a state change between those reads is a separate question. [Ordinary worker result and FD](../application-lifetime-refinement/README.md) |
| Last thread | With an empty cleanup-handler list, clear TSD-dirty low bit, self-linked thread list, joinable detach state 2, returning lock/signal-mask helpers and an eventual successful exclusive store, the native cancellation routine saves the original thread result and calls `exit(0)`. The linked on-exit hook is empty. With ordinary libc/stdio finalizer returns, `_Exit` requests AArch64 `exit_group(0)`. If that syscall returns, the program repeatedly requests `exit(0)`. The exclusive-store loop retries the same address after every failure and makes no progress guarantee. |

The gap between fresh startup and the connected close is now explicit. Early initialization and single-threaded fork do not imply that all later code preserves the cancellation word. The linked libc contains a writer to that field. Whole-worker exclusion of intervening writes, asynchronous signals and changes to the thread list remains open. The pending-branch proof is conditional on the sampled state. It supplies an execution classification rather than evidence that cancellation occurred in a deployed service.

## Finite public observations

`finite_interval` permits every finite prefix of the native cleanup landmarks to sit between arbitrary public observations. In the existing stopped observer, those private landmarks leave the public cut unchanged. Any public timing, read, status or callback effect must appear separately in order. The `shared_zero_status` theorem uses the ordinary controller status and cancellation exit argument computed from the native certificates. For common prior and later observations and an actually reported zero status, every classifier of that stopped view gives the same answer for the two paths, although the ordinary close-return flag differs. `status_only` proves that a status event alone cannot set the peer-EOF marker. A public rule may still choose to stop on that event. These are finite-trace results for every seed and public stopping rule; they supply no probability of cancellation or delivery. [Observer proofs](observer.rs)

Actual kernel process termination, report delivery, pending-state stability, callback and allocator effects outside the modeled spans, scheduler fairness, finalizer behavior and platform disposal remain external. Any intervening helper must preserve the relevant private caller frame, TLS, list links and globals except for its declared effects. The outcomes above concern control flow and public observations. Physical erasure and whole-session cleanup require independent qualification.

## Replay

| Service image | SHA-256 |
| --- | --- |
| Original | `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` |
| Framed | `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded` |

Use Python 3.12 with the repository native dependencies, Capstone 5.0.6, `triton-library==1.0.0rc4` built with Z3 and Bitwuzla, and the pinned Verus toolchain. Both solvers check the original instructions. The checker reads the ELF images and runs static proof tools. Linux syscall results are modeled at their ABI and all examples use public symbolic values. For the close wrapper's guarded `CCMN`, the proof uses the instruction's false-condition immediate NZCV semantics. The exclusive store uses Triton's successful model and a separate verified retry edge.

```sh
python3 proof/worker-cancellation/check.py \
  --elf "$ORIGINAL_SERVICE_ELF" --elf "$FRAMED_SERVICE_ELF" \
  --verus "$VERUS_DIR/verus" > /tmp/worker-cancellation.json
cmp /tmp/worker-cancellation.json proof/worker-cancellation/evidence.json
```

The receipt records native text hashes, both solver runs, the exact parent receipt, proof source digests and the Verus result. Negative checks ask the solver to refute overstrong assertions on the unchanged image and ask Verus to reject false conclusions about observed status and EOF. [Checker](check.py) · [Native obligations](proofs.py) · [Bounded memory and instruction semantics](machine.py)
