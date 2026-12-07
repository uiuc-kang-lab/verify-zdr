# Which handler produced the released answer when a connection stops?

A client may release an answer after it flushes its receipt while the service is still waiting to read that receipt. The theorem covers an ordinary return from the real service call, including an error. Given the two returned endpoints and their observations on the same FIFO connection, it proves the service reached its third emission. That emission carries the encrypted response produced after the actual handler call. [Application theorem](sessions.rs) · [Service return](../interrupted-service-response/README.md) · [Monitored client and packet arithmetic](../interrupted-client-exchange/README.md)

## Connecting the endpoints

The client has a capability from the monitored authorization path. The service wrapper preserves the result, handler and stream snapshots of its invocation. The application supplies a connection identifier, the start and end of an observation interval, and the correspondence of the four endpoint byte deltas to scheduled writes and reads. Other connections can make progress throughout this interval. The selected connection starts fresh or with all preceding writes consumed in both directions. Each endpoint can already have a different amount of recorded traffic.

From these inputs, the relay proof derives both byte-prefix relations. The client consumed three complete frames. The service could have written at most an offer and a handshake frame before its response attempt. A prefix of those two bounded frames cannot contain three complete frames. This argument extracts the third emission from the returned service regardless of its status. [Frame-count proof](reach.rs) · [Verified FIFO](../multiplexed-session-relay/README.md)

The final byte of the client's encrypted response has a read event and a unique earlier write at its socket, direction and offset. Both are inside the chosen interval. Across distinct sockets, or two ordered calls on a drained socket, the final response occurrences differ even if both calls exchange identical bytes. Associating the endpoint ledgers with the actual socket is an input. Equal byte content alone does not identify a socket. [Occurrence proof](occurrence.rs)

## Output and receipt

With the paired Noise slots, local provider interpretations and two reached attestation hash agreements, the proof identifies the client request as the input of the service's handler and the released answer as its completed output prefix. It carries the original approval decision and the conditional responder-ownership conclusion. The returned service status is determined by its actual consumed receipt and the two implementations' digests of that response ciphertext.

| Receipt bytes consumed by service | Digest agreement on this ciphertext | Service result |
| --- | --- | --- |
| 0–35 | Either | I/O error |
| 36 | Equal | Success |
| 36 | Different | Protocol error |

The I/O case includes a final response write or flush that reported failure after making the response available to the client. No receipt read is required in that case. A local Linux fixture exercises the real model with 0, 17 and 36 bytes delivered and a development attestation authority. [Runtime replay](../receipt-interruption-replay/README.md)

The result applies to finite interleavings of FIFO delivery and stopping at ordinary call returns. Deployment still requires authentic endpoint and connection attribution, qualification of the native handshake and providers, and the appropriate approval and release evidence. Active replacement or injection of wire bytes requires a separate cryptographic argument.

## Replay

```sh
source scripts/env.sh
python3 -B proof/relayed-handler-output/check.py --check
```

The checker restages the two source proofs with the exact relay module, verifies the full crate with one Verus worker, tests four semantic mutations, and compares the observed model receipt counts against the proved classification.
