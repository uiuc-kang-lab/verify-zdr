# Reading already queued bytes in the measured guest

On the published AWS AArch64 Linux `4.14.256-209.484.amzn2.aarch64` Image, the ordinary virtio vsock stream dequeue submits the next unread slice of the head packet to `_copy_to_iter`. A successful full copy advances the packet offset and total copied by exactly that slice length. A partially consumed packet stays at the head. A fully consumed packet is unlinked before another head can be selected. The source service accepts an AF_VSOCK stream and its `vsock` 0.5.5 implementation calls `recv` with zero flags. Both selected service profiles share this measured guest kernel. [Native cuts](packet_cut.py) · [Service](../../tee/nitro/src/bin/service.rs) · [Pinned kernel identity](../guest-worker-exit-mm/README.md)

## Executed cuts

Offsets below are file offsets in Image SHA-256 `03808bbf031a6f27178b35657e6b4b8cdf11820c349396407995ceeec82ec9b9`. The original kallsyms decoder resolves the linked functions. Each symbolic check establishes that its domain is satisfiable and that negating the result is unsatisfiable under both Z3 and Bitwuzla.

| Cut | Property under the applicable premises |
| --- | --- |
| Transport registration and receive dispatch | `virtio_vsock_init` supplies table `0x9e4030`; the global slot written by `__vsock_core_init` supplies operation `+0x48` at the `vsock_stream_recvmsg` indirect dequeue call. The linked entry is `0x6fab10`. These are decoded control landmarks. |
| Incoming data at `0x6faa10`, locked append at `0x6faa50` | The data operation initializes packet length and sets offset to zero. Given valid list links, the locked append links the new node after the previous tail, preserves the existing head on a nonempty queue and updates queue byte accounting. Empty, singleton and longer queues are covered. |
| Dequeue entry `0x6fab10` through `0x6fabdc` | With zero flags, nonempty queue and a positive request, an uncontended lock acquisition initializes the count to zero and selects the socket’s receive state. The destination iterator is at `msg+0x10`. |
| Head iteration from `0x6fabdc` through copy call `0x6fac24` | For packet length `L`, offset `O<L`, request `R` and prior count `D<R`, the arguments are `(packet_data+O, min(L−O,R−D), iterator)`. The signed width of the copy argument is checked for every `1 ≤ R ≤ 2³¹−1`, with arbitrary 32-bit packet lengths satisfying the premises. |
| Successful copy through `0x6fac78` and the following loop branch | The offset and count increase by the returned chunk. A completed packet is unlinked, its data and packet passed to `kfree`, and the counter for entire queued packets drops by its length. If demand and another packet remain, control returns to the head-selection cut. The other terminal cases reach `0x6face0`. All three residual length orderings are covered with and without a successor. |
| Positive exit from `0x6face0` through RET | With the original frame and matching stack guard, the function issues its credit notification, releases the lock and returns the accumulated positive byte count to the saved caller. |

The proofs assume ordinary execution at each stated cut, well-formed disjoint objects and usable buffers, representable counters, and the specified kernel/ABI layouts. They model a single consumer, uncontended ordinary locking and the selected queue links, cursor and counters remaining stable across the unlocked copy interval. The outcome of a competing read, packet append during that interval, or stalled lock requires its own scheduling argument. The original list validators return true on these valid links. Returning helpers preserve the caller's relevant objects and callee-saved registers. The user-copy contract transfers exactly the specified slice to the addressed iterator and returns its full length. Helper bodies, packet payload contents and CPU/device memory ordering are outside these instruction cuts. Six semantic controls substitute one instruction in the decoder view and require a satisfiable counterexample. [Checker](check.py) · [Receipt](evidence.json)

## Where a stream commitment must occur

This result begins at the receiving guest’s admitted data packet or its queue head. The virtio device, correct endpoint selection and the correspondence between its accepted packet sequence and a public trace are deployment premises. The trusted client connects over TCP on an external machine. The separate host relay copies between TCP and vsock. A completed sender write, a relay event, a positive client return and a guest queue append have different observation points. A blocking read can consume an append that happened after an earlier public observation. This proof supplies neither a distribution of short reads nor a required return time. [Client ingress](../model-decoder/second_flight_ingress.md) · [Relay](../../tee/nitro/src/bin/relay.rs)

In the guest's linked receive dispatcher, local receive shutdown is tested before queue inspection, even on positive demand. On an ordinary established, locally open endpoint, an empty-queue check can lead to a peer send-shutdown check, a wait, timeout or error. An empty queue alone does not imply EOF. The receipt records these decoded landmarks. The executable symbolic paths above concern positive guest dequeue and supply no client TCP or EOF equivalence. [Client-side EOF proof](../native-partial-handshake-stop/README.md)

## Replay

Use Python 3.12 with Capstone 5.0.6 and triton-library 1.0.0rc4. Supply the published ARM64 `Image` and the locked crates.io `vsock-0.5.5.crate` from the Cargo cache. The checker validates their digests and never boots the Image or opens a socket. The optional `--source-root` points to a complete checkout when running from a sparse worktree.

```sh
python3 -B proof/guest-vsock-dequeue/check.py --kernel "$GUEST_IMAGE" \
  --vsock-crate "$VSOCK_CRATE" --check
```
