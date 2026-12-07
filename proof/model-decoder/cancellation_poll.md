# From the model’s cancellation check to Linux ppoll

On both pinned service images, the inline prefill check and the out-of-line generation callback poll the descriptor captured by the producer. Each invokes AArch64 Linux syscall 73 with one eight-byte `pollfd`, requested events `POLLRDHUP` (0x2000), an initially zero result field, a zero timeout, a null signal mask and sigset size 8. The checker executes the linked musl wrappers through the syscall instruction and back to the generation branch or callback return. [Machine checker](check_cancellation_poll.py) · [Prefill caller](GENERATION-PREFILL.md) · [Emission caller](GENERATION-EMISSION.md)

For one normal Linux return, cancellation is true exactly when the syscall returns an errno or the returned event field contains at least one bit in `0x2038`. These bits denote peer write shutdown, hangup, socket error and invalid descriptor. The symbolic input covers every 16-bit event field, both possible nonnegative ready counts for one descriptor and all kernel errors from 1 through 4,095. An interrupted call with no pending thread cancellation returns an error and cancels this generation. Success preserves the previous thread-local errno. A kernel error stores its positive errno in that thread's slot.

The checker verifies both ordinary musl routes with cancellation enabled or disabled and no pending asynchronous thread cancellation. It checks the original caller’s descriptor, stack and saved registers, the stack arguments at the syscall, the predicate at the generation cut and the userspace store footprint. It assumes valid separate object and stack storage, an initialized musl thread, normal syscall return and the kernel’s ordinary `ppoll` memory effects. These are per-call results. The time and joint distribution of kernel responses depend on the OS and the scheduled connection. The generic source caller permits at most 2,304 cancellation queries in one admitted generation, across arbitrary callback answers. [Generation query budget](generation_poll_budget.md)

The native fixture repeatedly calls the same linked callback on a local socket. Idle and readable sockets give false. Shutting down the peer’s write half makes the next observation true, and closing that peer keeps it true. The same callback also handles an ignored descriptor and an invalid one. Each binary was run with two emulated CPUs and both musl routes. A single constant cancellation bit for a whole generation cannot reproduce every such prefix. [Fixture](cancellation_poll.S) · [Proof and replay evidence](cancellation_poll_evidence.json)

To replay, use the pinned Python proof environment from the native model checks, an AArch64 Clang/LLD, an ARM64 QEMU user runner and Linux socket pairs.

```sh
python3 proof/model-decoder/check_cancellation_poll.py "$ORIGINAL" "$FRAMED" \
    --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" > /tmp/cancellation-poll.json
cmp /tmp/cancellation-poll.json proof/model-decoder/cancellation_poll_evidence.json
```
