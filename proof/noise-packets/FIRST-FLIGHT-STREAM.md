# First-flight bytes at the client and responder

For the selected ARM64 client and either selected service image, the first Noise flight has a four-byte big-endian length, a 32-byte public key and a 16-byte tag. Two events affect its simulated history. The client publishes the generated flight to the reduction before attempting the header write. The responder consults that history when it dispatches a complete 48-byte body. A reader can pause between any two transfers or between the last transfer and dispatch. Publications during either interval can affect its decision. The public network observation consists of the bytes transferred at the observed cut. The reduction keeps the full generated flight internally. [Verified stream adapter](flight_stream.rs) · [Game correspondence](FLIGHT-HISTORY.md)

| Native event | Effect in the verified adapter |
| --- | --- |
| Client generator produces a first flight | Append that addressed output to the existing history and create a writer at byte zero. A refused or silent attempt creates no writer. |
| Positive client write | Append exactly the returned count from the pending header or body suffix to the sent prefix. The header finishes before the first body write. |
| Positive service read | Append precisely the received bytes. Read the four-byte header, then up to the declared body length, with a 48-byte limit. The two endpoints can use different transfer sizes. |
| Interrupted transfer | Retry the same bytes and preserve the cursor. |
| EOF, zero write, or ordinary terminal I/O error | Stop that operation. Incomplete input makes no oracle call. Previous client publications survive a failed write. |
| Invalid header or short complete body | Zero and lengths above 48 are rejected after the header. A length from 1 to 47 consumes the entire declared body before the handshake length check rejects it. Neither case consumes a responder submission. |
| Dispatch of an exact frame | For an admitted context, forward the 32 key bytes and 16 tag bytes to the same game. Return its exact response or silence. The class decision uses all earlier publications in that context at dispatch. A spent or unadmitted context makes no new game call. |

**Client.** The accepted Ready continuation puts the original writer's packet at caller SP+0x30. The next native code starts at `0x383528`, initializes the header, and repeatedly calls Linux `sendto` with the same descriptor, the first unsent byte and the remaining extent. The machine check covers ordinary uncancelled musl execution, both syscall sites, the linked error table and the application's terminal I/O error. [Client packet origin](../model-decoder/CLIENT-SECOND-FLIGHT.md) · [Client send proof](../model-decoder/first_flight_client.md)

**Responder.** After a successful offer write, both qualified workers call their frame reader with the accepted stream, a 48-byte destination and a limit of 48. At both read sites the linked Linux `recvfrom` passes the original descriptor, destination and remaining count. For kernel errors from 1 through 4095, only `EINTR` returns the interrupted class to that loop. The proof checks both the 133-entry errno conversion and the 122-entry Rust error-kind table, including holes, out-of-range values and installing the active callback table. The frame-reader induction identifies each accepted byte. At dispatch, the worker's own Started value takes a complete body into the Noise reader. On the nonzero-DH path the original tag reaches the decrypt call with nonce zero, the derived key and 32 bytes of transcript associated data. The exact-frame dispatch cut precedes authentication. The [native verdict proof](../model-decoder/first_flight_verdict.md) shows that a mismatched RFC 8439 tag returns through the worker error path before reply generation. A matching tag returns the received peer key and commits the updated handshake state. Both reader paths clear the 32-byte installed key. [Linux receive proof](../model-decoder/first_flight_recv_evidence.json) · [Worker and tag proof](../model-decoder/first_flight_responder.md) · [Accepted frame proof](../model-decoder/ACCEPTED-REQUEST.md)

**Interleavings.** Verus proves each stream transition for every legal chunk, cursor and valid history. The erased Rust tests schedule a publication at every one of the 53 boundaries in the 52-byte wire frame, including after the final read. They check two contexts under different read partitions, every incomplete read and write prefix, all 47 short body sizes, and altered key and tag bytes. The deterministic test oracle exposes which bytes and context it received. The prior Snow fixture qualifies the cryptographic handshake example separately. [Stream replay](flight-stream-evidence.json) · [Test schedules](flight_stream_vectors.rs) · [Snow fixture](flight_history_vectors.rs)

These are local correspondences. Joining a particular sender to a receiver requires the bytes actually delivered by the network. A changed incoming frame is classified using those received bytes. The [verified scheduler](FLIGHT-SESSIONS.md) retains the reads and writes in one game instance. Applying the result in the deployment theorem still requires a schedule correspondence for the native operations, stable live buffers and platform contracts, the public-key projection, and the joint law of observations and failures, including asynchronous cancellation. A matching public-key class identifies no private request owner. [Experiment](../../assurance/security-experiment.md) · [Application obligations](../../assurance/APPLICATION-PROOF.md#remaining-proof-obligations)

## Replay

From the repository root with the recorded ELF files, pinned Verus toolchain and native proof dependencies, run

```sh
source scripts/env.sh
python3 proof/noise-packets/check_flight_stream.py
python3 proof/model-decoder/check_first_flight_client.py "$CLIENT"
python3 proof/model-decoder/check_first_flight_recv.py "$ORIGINAL" "$FRAMED"
python3 proof/model-decoder/check_first_flight_responder.py "$ORIGINAL" "$FRAMED" --solver "$(dirname "$ZDR_VERUS")/z3"
```
