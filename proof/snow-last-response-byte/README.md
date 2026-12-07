# A two-slot Snow worker at the final response byte

Starting from the published 36-event public prefix, client 0 is waiting for the final octet of a 32-byte response and client 1 has already completed. This checker runs 257 fresh processes with the same two-slot worker and ordinary Snow backend. Each process completes both real fixture handshakes and flushes the same packet, quota and byte-count transcript before receiving its continuation. The verifier supplies each possible octet once, and EOF once. [Common cut](../blocked-client-packet-replay/README.md) · [Addressed native return and later verdict](../queued-authentication-verdict/README.md)

| Released to slot 0 | Actual Snow initiator receives on slots 0, 1 | Generated post-cut marks, including slot selection | New receipt frame |
| --- | --- | --- | --- |
| The original terminal octet, `54` hexadecimal | 1, 0 | 0, 6, 7, 8, 9, 10, 11 | Four-byte length and 32-byte digest |
| Each of the other 255 octets | 1, 0 | 0, 6, 7, 8, 9, 10, 12 | Empty |
| EOF | 0, 0 | 0 | Empty |

The same process code handles every choice. It takes no later native word, verdict, case name or candidate suffix table. After receiving an octet it advances the real incomplete read, offers the two opening-call marks, and submits the assembled operand to its ordinary addressed worker. It then offers the three return marks. The next mark comes from the actual Snow opening result. The original receipt decision and write generate the actual frame on success. The internal backend audit is buffered until the branch has been offered. After each selection or PC the driver flushes and waits for a constant `NEXT`. No future value is supplied by that acknowledgment. EOF drives the ordinary stopped read and exercises the empty-dispatch path. [Continuation](continuation.rs) · [Build against the original game](worker_build.py)

The shared seven-port count before release is `[1,2,2,2,2,2,2]`. On delivery of an octet, only slot 0's initiator-receive count increases, including on a silent return. On EOF every count stays fixed. Client 1 retains its cumulative 118 sent and 88 received bytes in all 257 runs. Slot 0 finishes at 118 sent and 88 received bytes on acceptance, 82 and 88 on rejection, and 82 and 87 on EOF. Values are public fixture bytes at the addressed packet boundary.

## Observation and replay

The initial 36-event monitored word is supplied by the preceding two-client experiment. For the suffix, the driver derives each destination PC from the phase definitions in the checked 13-site client observer. The observer separately reclassifies every distinct generated suffix and its prefixes, including the shared failure PC. The three archived native continuations are used only as comparison anchors for the newly generated outputs. This software article does not run the native client or establish equality to it on the other 254 choices. A joint proof can compare the ordered rows from `rows.expand(receipt)` with a separately obtained native experiment. [Rows and digest convention](rows.py) · [Full replay](check.py)

The projection covers the selection and watched PCs, actual seven-channel charges, public byte counts, and the terminal receipt. It gives no instruction timing, syscall delivery schedule, physical access trace, or probability for deployment. EOF contributes the selection alone to this 13-site suffix. A monitor that watches an additional I/O-stop location has a different alphabet. The fixed public seeds, test request and response, and initial handshake schedule are the ones bound by the predecessor.

Run with the repository's pinned Rust, Verus and offline Cargo registry. Provide an executable temporary directory with enough space for one shared Cargo build. A sparse checkout can pass `--source-root` pointing to the full checkout.

```sh
source scripts/env.sh
CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=1 \
  python3 -B proof/snow-last-response-byte/check.py
```

The replay compares the frozen receipt and tests the charged owner, framing, cumulative counts, branch timing and an uncharged EOF. Two separate controls send a verdict in place of the required progress acknowledgment, once at issue and once after the unclassified returns. Both must stop without another public event. [Evidence](evidence.json)
