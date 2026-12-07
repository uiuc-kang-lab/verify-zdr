# Protected recipient acknowledgement

The enrolled service-bound origin's recipient writes the fixed 27-byte encrypted acknowledgement at `0x1a867a`. The sender reads it at `0x1a7b5e`. The socketpair is local to the guest. The sender has already consumed the complete attestation offer and second handshake message. The recipient sends the ACK only after it accepts the encrypted request and its evidence. This establishes the frame boundary for the ordinary successful transaction. The private slots and ACK ciphertext are absent from the public completion frame.

## Ordinary positive transfers

For either endpoint the ELF and linked libc execute **25 fixed user instructions plus the following number per positive syscall**. Each count starts at entry to `UnixStream::write_all` or `default_read_exact` and includes its return and the user-mode syscall instruction. The direct call instruction in the enclosing application is charged to that caller.

| glibc cancellation state at syscall | Per positive return | One complete ACK |
| --- | ---: | ---: |
| Single-thread flag set | 62 | 87 |
| Multithread, cancellation disabled | 64 | 89 |
| Multithread, thread exiting on the checked direct path | 66 | 91 |
| Multithread, cancellation enabled, no pending cancellation | 93 | 118 |

The positive-success path inspects the result and room remaining and uses each returned count to advance the buffer pointer. Each syscall requests the remaining suffix beginning at the sum of previous returns. Equal counts of calls per cancellation state suffice for matching retired totals. For an equal sequence of syscall buffer ranges relative to each ACK allocation, the prefix sums must also match. The userspace loops and libc wrappers do not inspect the bytes in the requested buffer. Addresses of unrelated allocations, stacks and TLS require their own placement relation.

## Guest kernel and transfer sizes

The shared, pinned guest kernel installs the initial socket send buffer from a data word initialized to 212,992. On the ordinary AF_UNIX stream send path, with `MSG_NOSIGNAL`, the chunk length is the minimum of the remaining request, 36,544, and half the socket send buffer rounded down minus 64. Every send buffer of at least 182 admits this entire ACK. The kernel sets the skb length to 27, copies all 27 bytes before queueing, adds the complete chunk to the sent count, and finishes the message. An allocation or copy failure before the first enqueue cannot return a positive partial charge from that queueing step.

For a sole fresh ACK skb at the head of the normal receiving queue, with zero offset and 27 bytes requested, the ordinary stream reader selects the minimum of 27 available and 27 requested. Its successful actor returns the selected copy length. The reader increments its byte count by 27, decrements the remaining request to zero and returns the copied count. On this path each address range is the original 27-byte range and each endpoint uses the one-transfer column. The kernel can wait for the peer before this copy.

These conclusions use a connected, exclusively owned stream with the ordinary protocol installed, sufficient send buffer, normal flags, intact stack, uninterrupted successful syscalls and ordinary copy to a valid user buffer. The checked default is the value in the kernel image. The checker does not sample runtime sysctl state, socket options or glibc cancellation flags in an enclave. Matching user-mode totals still needs the relevant cancellation state on each endpoint. Time spent blocked, kernel retired work, other streams, signal handlers, errors and cancellation are outside these counts.

## Replay

Use the pinned enrolled origin executable, its guest libc, and the decompressed guest kernel ELF. The kernel identity and EIF extraction are documented in [guest-perf-dispatch.md](guest-perf-dispatch.md). From this directory run

```sh
python3 check_recipient_ack_io.py "$V3_ACK_ORIGIN" "$V3_ACK_LIBC"
python3 check_recipient_ack_kernel.py "$V3_ACK_KERNEL"
python3 -m unittest -v test_recipient_ack_io
```

Export the three variables for both artifact-backed tests. The unprivileged socketpair test also runs independently. The negative controls reverse the compiled suffix-pointer increment and alter the kernel send-buffer subtraction while bypassing only the outer digest gate.

## Other protected transaction frames

The same argument applies successively to the nine frames of the protected slot transfer. In order, the write sizes are 32, 4, offer length, 48, 48, 4,505, 4, evidence length, and 27 bytes. The offer and evidence bodies are nonempty and bounded by 16,560 and 16,384 respectively. Each receiver requests exactly the matching width. In particular the 4,505-byte slot ciphertext occupies one skb on the successful ordinary path. An skb can have nonlinear payload storage while still being enqueued as a single unit.

With a send buffer of at least 33,248 on each endpoint, the ordinary size calculation admits every frame. Starting just after the epoch and selector have been consumed, each successive read consumes its own complete skb, including when a following write has already queued another skb. There are nine successful positive calls per endpoint. If its glibc cancellation class stays constant over these calls, the I/O method contributions total 783 (single-thread), 801 (disabled), 819 (exiting), or 1,062 (enabled). This accounts for the user-mode socket methods only. The two variable document lengths still affect buffer footprints, initialization, parsing and cryptography. Allocation, the epoch/selector preamble and application caller instructions lie outside this subtotal.

```sh
python3 check_recipient_stream_dialogue.py "$V3_ACK_ORIGIN" "$V3_ACK_LIBC" "$V3_ACK_KERNEL"
```

## Selecting the ordinary glibc state

The ordinary role-specific result is **205 user instructions for the ACK** and **1,845 for all nine paired socket method calls at each endpoint**. The sender executes 118 instructions per read or write and the recipient-child executes 87. These contributions include user-space cancellation dispatch.

On fresh base-namespace execution the enrolled loader resolves the private libc initializer and passes 1. The initializer writes this argument to the single-thread flag. The loader zeroes the 2,368-byte thread-control block, including the cancellation word at offset 776, before installing the FS base. The sender starts the relay thread before sending the protected slots. The first `pthread_create` clears the single-thread flag. Scanning the linked libc text for direct references to the internal flag and the public pointer finds two clear sites and the early initializer. Successful joins leave it clear. For a continuing sender main thread using its default cancellation setting, the checked enabled branch follows.

The recipient-child runs a fresh executable with an empty environment. The origin ELF's Rust thread-creation sites belong to the sending-side relay and slot stage. Its other native `pthread_create` caller belongs to the OpenSSL spawn helper, whose only direct call chain starts in the Argon2 KDF. The ordinary recipient selects SHA-384 and public-key signature verification. The origin has no relocation for `pthread_cancel`, `pthread_exit`, or `pthread_setcancelstate`. The derivation assumes the selected providers and loaded libraries do not start another thread or cancel or disable cancellation on the sender main thread, and that no loader interposition or external signal handler alters this state. The checked caller inventory covers the executable's direct references. It does not close every indirect target or prove arbitrary provider behavior.

The optional local probe executes the enrolled loader and libc in a separate test process. It checks both flag values at startup, immediately after creation and after join, then verifies that a fresh exec resets even an intentionally disabled cancellation state. This probe supplies a replay of the runtime lifecycle on the host. No guest instructions are measured by the probe.

```sh
python3 check_recipient_thread_state.py "$V3_ACK_ORIGIN" "$V3_ACK_LIBC" "$V3_ACK_LOADER" "$V3_ACK_KERNEL" --probe
```
