# Two live TCP workers with private delivery

The fixture starts two independent local TCP connections with locally signed offers, fresh Noise handshakes and distinct client requests. A public controller routes one command at a time to the selected endpoint. A read performs actual TCP reads up to the selected budget while the protocol endpoint waits. Launching B uses the first 11 bytes of A’s encrypted request and fresh local randomness to generate B’s challenge. A byte from that same prefix selects the first request-read budget for B. [Worker and socket adapters](replay.rs)

The controller alternates request and response reads between workers. An exact fill leaves the phase open. A subsequent positive-budget read can return zero bytes and advance to the next phase. The adapter derives this boundary from the length in the frame header. Both connections stay open across the affected reads. For each worker the five phases are the offer, first flight, second flight, request and response. The complete request is 16,425 bytes and the response is 61,474 bytes. [Addressed phase rules](../padded-worker-population/routing.rs)

| Action | Checked outcome |
| --- | --- |
| Launch and enroll | Each independent pool verifies its offer, binds its own connected peers and registers its own protected request. A mismatched attempt is refused. |
| Receive B, then A | The actual client writes and flushes a 36-byte framed SHA-256 digest of its own response ciphertext. Each private recipient receives its own complete result record once. A second pool operation on the consumed address is refused. |
| Confirm A, then B | After both client releases, the independently scheduled service reads accept the two matching receipts. The environment supplies a one-bit signal derived from B’s private result for the first confirmation choice. The host’s other choices use public data. |

Each public worker ordinal maps to a distinct local pool, context and attempt. Each pool’s sole enrolled route has local socket index zero. The test compares every received public byte with the writes on the opposite end of the same connection. It also compares each full client and service byte stream with the frames assembled by the public controller. The capture retains every phase frame in base64, every receipt in hex, the addressed read budgets and offsets, and the separate synthetic private deliveries. Fresh keys and locally signed offers change the bytes across reruns. [Captured schedule and byte streams](replay-evidence.json)

Run the following commands from the repository root. The first builds and runs the original staged padded socket pool using the offline Cargo fixture. The second reconstructs the saved public reads, private record digests and service receipts directly from the capture.

```sh
python3 -B proof/padded-joint-schedule/replay.py
python3 -B proof/padded-joint-schedule/replay.py --check-capture proof/padded-joint-schedule/replay-evidence.json
```

The replay exercises honest completed connections, controlled read budgets and explicit receipt activation. The stored read boundaries come from the fixture’s framing adapter. Live kernel segmentation, timing, native Nitro attestation and the production distribution of worker launches remain separate obligations. [Replay checker](replay.py)
