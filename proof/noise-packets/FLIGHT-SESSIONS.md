# Scheduling first flights across sessions

The first-flight scheduler owns one handshake history, the pending client writes and one incoming read slot per enrolled responder context. Its callers can enroll, schedule, interrupt, stop, deliver chosen bytes or dispatch a ready frame. Creating an honest output returns its call and a write handle. Only a successful transfer exposes the accepted part of the frame through the write API. A later send on the same handle begins at the next unsent byte. Publication, partial delivery and responder dispatch can therefore occur at distinct positions in a public schedule. [Scheduler](flight_sessions.rs) · [Receive pool](first_read_pool.md)

A write handle is the index of a successful publication, even if attempts publish out of order. It stays bound to that publication for its lifetime. The exact emitted bytes are a slice of the publication's four-byte length, 32-byte key and 16-byte tag. An interruption preserves progress. Completion or a terminal error permanently closes the write slot. A bad handle or impossible progress count emits no bytes. Schedulers represent a kernel zero or hard error with the terminal event. The reduction retains the original publication after a stopped write. [Stream transitions and native cutpoints](FIRST-FLIGHT-STREAM.md)

On the receive side, each context has one slot. Its buffered bytes can come from an honest writer, a relay, or a source selected by the adversary. Delivery to one slot preserves every other slot and pending write. A complete admitted frame is classified using the addressed context and the history at dispatch. The same game receives the exact key and tag. Dispatch spends that context's slot even if the game refuses the call. The simulator can inspect the classification and reply internally. [History theorem](FLIGHT-HISTORY.md)

For `E` configured epochs and `C` attempts, the live input prefixes plus the 52-byte capacity of every allocated writer slot occupy at most `52(E+C)` logical packet bytes. This counts even spent writer slots at their original size. Over an entire run, the scheduler emits at most 52 bytes per successful publication and at most `52C` first-flight bytes in total. Its proof increments the cumulative count only by the length of the fragment actually returned. Stopping partway through a write preserves the bytes already charged. The game history, allocation overhead, returned fragments and operating-system buffers have separate storage costs. [Bound and transition proofs](flight_sessions.rs)

The compiled checks exercise all 53 boundaries in a first-flight frame, including stopping the client and supplying independently chosen remaining bytes. Another 192 schedules interleave two writers using every possible positive first header and body count. The checks cover out-of-order publications, invalid counts, an independently addressed reader, silent initiators, retries, reuse and early stop. Verus checks the transition contracts for every admissible history and count. [Compiled schedules](flight_sessions_vectors.rs) · [Verification record](flight-sessions-evidence.json)

The application scheduler continues the same handshake history into the second flight, encrypted request, encrypted response and ciphertext receipt. The deployed reduction still needs to map each endpoint event to its native cut and reproduce the full timing, access, failure and private-output distributions. [Application scheduler](APPLICATION-SCHEDULER.md) [Application criteria](../../assurance/APPLICATION-PROOF.md#remaining-proof-obligations)

## Replay

```sh
source scripts/env.sh
python3 proof/noise-packets/check_first_read_pool.py
python3 proof/noise-packets/check_flight_sessions.py
```
