# From a native cancellation observation to one addressed public computation

For a class-miss responder with a flushed second flight, the scheduling registrar binds its actual context to a public worker and a fresh row. The verified observation board and poll port route only completed cancellation checks for that grant. An emitted response carries one ordered public stamp for every poll the concrete model consumed, up to the existing 2,304-poll bound. Each stamp identifies the row, context, worker, poll ordinal, ppoll result class, cancellation decision and the public trace indices of syscall entry and return. [Wire theorem](poll_observations_wire.rs) · [Scheduled producer](scheduled_external.md)

## What the observer uses

The experiment authorizes scheduling identities, syscall kind and result class, cancellation and closure. The input to the model-side observer contains those data. The socket descriptor, pollfd contents, errno value, request text, request ID and model buffers are absent. On normal return the pinned native callback computes cancellation from a syscall error or the relevant returned event bits. An error class therefore requires cancellation. A successful result class still requires the authorized cancellation decision. The observer waits for a completed observation before supplying either a continue or cancel decision. This avoids inferring continuation while a syscall or cancellation decision remains pending. [Leakage definition](../../assurance/security-experiment.md) · [Selected native predicate](../model-decoder/cancellation_poll.md)

The registrar's worker-to-connection association and the timely availability of this public signal are explicit premises. The reported row and ordinal are derived from public registration and ordered observation of that worker. A row rejects a return before a matching entry, a wrong worker, context, row or ordinal, and any return after cancellation or a stop. Only an accepted return mints a token. Token fields are private and an invariant Rust lifetime binds it to its registry. On a platform-sized trace-index or ordinal limit it fails closed. [Verified board and tokens](poll_observations.rs)

## Interleaving and missing observations

The inbox stores tokens for already observed returns. It removes the earliest token for the requested row only when the ordinal matches. Otherwise it leaves the queue intact. Removing one row's token preserves the order and ownership of every other token. A live port requests the next observation using only its public route and ordinal. A missing or invalid token produces an unavailable answer. The inherited external continuation consumes the epoch and emits no ciphertext in that case. A matching continue or cancel token supplies its observed decision. The public stamps must have strictly increasing entry and return times within the row. [Routing and provenance](poll_observations.rs) · [Verification and controls](check_poll_observations.py)

The integration fixture runs two live QEMU processes on separate Linux sockets using the framed service image's linked cancellation callback. A separate Rust process holds two addressed class-miss continuations of one packet scheduler. On an input request from that process, the harness advances native callbacks, obtains the Linux result class from QEMU and the decision returned by the linked code, then sends only the normalized public returns. Trace text and socket descriptors stay in the test harness. Syscall entry/return pairs are reconstructed from completed observed calls. The phase proof also covers prefixes ending after entry.

On the recorded interleaving, A continues, B continues, then closing A's peer cancels A. B's earlier return stays pending while A emits its response. B next continues while readable, and closing B's own peer cancels B. The Rust process checks each current request ID, complete framed ciphertext and receipt. Additional cases cover an unfinished call, a foreign token, a skipped ordinal, an error, a readiness return with continuation, and a stopped worker. Both musl routes on the emulated max and Cortex-A53 CPUs reproduced the five-return trace. The live two-model composition runs on the max CPU's checked route. [Model and socket vectors](poll_observations_vectors.rs)

This covers the addressed public-observation projection and the concrete fixture. A general ideal-world coupling must still supply the right observation at the right computation step for the selected native worker. Native return timing, scheduler distribution, synchronous availability, fork/connection registration and the ideal owner of an unregistered wire request remain outside this result. The harness runs the linked callback instructions under emulation with two live sockets. A two-instance attested Nitro run would supply separate deployment evidence.

## Replay

With the pinned native proof environment, service ELF, public BF16 weights and tools from the selected machine proof, run

```sh
source scripts/env.sh
python3 proof/noise-packets/check_poll_observations.py --service "$FRAMED" --weights "$WEIGHTS" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" > /tmp/poll-observations.json
cmp /tmp/poll-observations.json proof/noise-packets/poll_observations_evidence.json
```
