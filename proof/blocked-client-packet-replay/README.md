# A blocked client and a completing peer on the shared Snow worker

A single worker executes two addressed Noise NK exchanges. Client 0 receives the header and 31 of the 32 response ciphertext bytes. Client 1 then completes its entire exchange. The checker starts three identical workers in separate processes, checks their reports through this common cut, and prints the SHA-256 commitment before sending any continuation to any process. Each process owns one stateful Snow game, one quota and two resident clients.

| Client 0 continuation | Sent / received at the client | Actual client response opens after the cut | Receipt |
| --- | --- | --- | --- |
| Complete response | 118 / 88 bytes | One, authenticated | 36 bytes |
| Archived rejected final byte | 82 / 88 bytes | One, silent rejection | Empty |
| EOF before the last byte | 82 / 87 bytes | Zero | Empty |

Client 0 has sent 82 and received 87 bytes both before and after client 1 completes. The driver attempts dispatch at both points, observes refusal and checks that no receipt can be written. Client 1 has sent 118 and received 88 bytes at the cut. The worker counts and the separately measured backend calls agree after both snapshots and at every terminal snapshot.

## What the checker compares

The executable runs the unchanged, erased `Board::release`, `serve`, `Worker::execute`, `Quota::tick` and `Board::deliver` stages from the overlapping packet arbiter. Every setup, read, write, flush, dispatch and result in this fixture goes through the same board and worker. A read-only audit of the backend calls records the actual address, input bytes and return as it delegates to the pinned real Snow game. It checks request opening before the service uses the ordinary gate and response encoder. The client validates its actual opened record and flushes the receipt before the fixture credits delivery. The two sessions use the published deterministic handshake seeds, request body `A`, zero request ID and answer `public`. Both peers use the original vendored Snow handshake and zero-counter first transport records.

The checker compares all nine common transfers, their order, client socket byte totals and terminal outcomes with the frozen two-client ARM64 observation on `max` and `cortex-a53`. It checks the second client's exact receipt frame against the native byte listing. For the first client's successful receipt, the native archive records the frame size and its SHA-256 digest. The checker compares that digest and checks the complete frame against the independently computed SHA-256 of the actual ciphertext. The native result records a private length and ten-byte prefix. The fixture also checks its full private answer against the public test vector. Native error 1 corresponds to an actual silent Snow return, and native error 3 corresponds to EOF without an open. The checker recompiles the archived public instruction decoder with strict Verus and replays the native words. It compares seal, open, Snow encrypt and Snow decrypt issues and returns by client with the measured backend calls at the first hold, the joint cut and each terminal snapshot. The native instructions and socket observations come from the pinned parent receipt.

The committed diagnostic report includes the public test records and both peers’ backend observations. It is available to the fixture checker. A deployed observer would require a separate public projection. Each input pipe carries only the archived one-byte or EOF decision after the common report. The backend observes the real service seal before that decision. The reserved output buffer holds the actual emitted frame, and the client receives only its recorded prefix. The host uses separate framing-header and body reads. It compares the ordered peer transfers and totals at the selected cuts. The report's port vectors use the seven charged inputs of the regenerated packet game. Negative controls change observed counts, a reported wire prefix, an open operand or a private delivery address and require the corresponding comparison to reject.

The measurements cover three fixed continuations and two public test sessions. Deployment scheduling, wall-clock behavior, entropy, private application answers and the probability law relating deployed executions to game executions remain open.

## Replay

From a complete checkout with the pinned repository toolchain and offline Cargo registry, run

```sh
source scripts/env.sh
python -B proof/blocked-client-packet-replay/check.py --check
```

`TMPDIR` may name an executable RAM-backed build directory. `--sources PATH` supplies a complete parent checkout when replaying from a sparse worktree. Omitting `--check` writes the canonical JSON receipt to stdout. The prospective cut commitment goes to stderr.

[Native cut and continuations](../blocked-client-continuations/README.md) · [Shared packet arbiter](../overlapping-packet-arbiter/README.md) · [Snow game](../noise-packets/snow_traffic.rs)
