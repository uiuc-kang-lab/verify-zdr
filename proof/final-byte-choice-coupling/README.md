# Choosing the last byte after a shared public prefix

In the published two-client test, client 1 has completed while client 0 is one byte short of its first encrypted response. This comparison starts at the supplied 36-event trace of scheduled client slots and watched ARM64 instruction addresses. One public strategy can use that trace and an arbitrary shared random seed to supply any octet, close the stream, or leave it untouched. It receives the same stopped observation on each side of this comparison. [Common cut](../blocked-client-continuations/README.md) · [Earlier three continuations](../queued-authentication-verdict/README.md)

On the native side, 256 calls to the pinned client’s `Awaiting::finish` executed on each of two emulated CPUs. The six watched instructions for each completed frame come from those runs. The slot selection, EOF and socket totals use the earlier paired observations and the ordinary caller contracts. The accepting receipt matches the paired native wire commitment. The right side uses the original stateful Snow worker. The checker independently expands both sources, compares all 256 octets and EOF on each CPU profile, and verifies the unique accepting octet (`0x54`). The other 255 octets reach rejection. EOF ends without a response open. Holding contributes the empty continuation without a terminal event. [Native octet evidence](../native-last-response-byte/README.md) · [Snow octet evidence](../snow-last-response-byte/README.md)

A watched event carries either a `Schedule(slot)` or an `Access(pc)`. The public final-byte or EOF decision precedes its post-cut events. At the end, one separate terminal observation contains client 0's cumulative sent and received bytes, its receipt wire length and the SHA-256 commitment to that wire. For an empty receipt the commitment is the SHA-256 of the empty string. No private result or error code enters this observation. A rule that stops earlier cannot see that summary. The comparison preserves the watched order and final socket observation. The timing of the transfer relative to intermediate instructions remains open. [Projection](projection.py) · [Stopped public observer](../ideal-attestation/stopped_public_observer.md)

The executable `certify` returns true exactly when the common words and all 257 indexed suffixes and terminal reports match. The branch and visibility lemmas check the row chosen for EOF, the row indexed by each octet, and the point at which the terminal observation can be exposed. The `mass` theorem quantifies over any finite nonnegative weighting of the strategy's seeds, any shared public stopping rule, and any final Boolean test of the seed and its stopped view. The accepting masses agree exactly, including decisions to stop before the common cut. There is no uniformity requirement on the host's choice. The verified comparison rejects changed common schedules, swapped octets, missing or altered events, and a changed EOF receipt. [Proof](coupling.rs) · [Checker](check.py)

This equality covers a fixed client, two public sessions, a supplied pre-cut schedule, the finite choice at that cut and the stated output projection. It leaves deployment scheduling probabilities, other frame prefixes, private inputs, wall-clock behavior and the full leakage experiment open.

Run in a complete checkout with the repository's pinned Verus and Rust toolchain.

```sh
source scripts/env.sh
python3 -B proof/final-byte-choice-coupling/check.py --check
```

For a sparse checkout, `--sources PATH` selects the complete tree containing both frozen experiments. `TMPDIR` may point to RAM-backed scratch storage. Omitting `--check` prints the newly computed evidence.
