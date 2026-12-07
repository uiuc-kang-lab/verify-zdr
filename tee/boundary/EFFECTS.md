# Checked application stream writes

`src/effects.rs` is executable Verus code used by **both endpoints** in
`tee/nitro/src/protocol.rs`. It calls the existing checked attestation/handshake,
client capability, and server `composition::serve` functions. There is no trusted
adapter that accepts an entire request and promises to return safe ciphertext.

`Report.events` is an erased proof trace of attempted frames. An encrypted event
records the actual pre-encryption transport, exact ciphertext, and exact selected
plaintext, with that transport's `outgoing` relation. A public event identifies a
protocol phase. Public byte length alone does **not** establish its origin:

- `connect` writes its supplied generated challenge, then the exact first Noise
  message returned by `client::approve`. Successful establishment retains the
  same approval snapshot.
- `serve` writes the canonical issued offer, then the second message in the
  completed server transport's transcript. `server_handshake_origin` ties that
  transport to the same issued offer, deployment, limits and session binding.
  The response encryption descriptor retains that session and transcript. Its
  plaintext comes from the actual handler's allowed output through
  `composition::response_for`. The exported witness binds that invocation to
  the exact authenticated prefix of the receive buffer; at most one handler
  invocation occurs. The production `confined_producer::service::serve` checks
  this relation with the concrete model producer in the same source theorem.
- `request` writes the exact encryption of the supplied request ID and body.
  After an authenticated, ID-checked response, its only further write is the
  digest of that **actual received ciphertext buffer prefix**, not an arbitrary
  value existentially called ciphertext. The authentication relation and exact
  response validation are exported even if the receipt write fails.

`trace_of` proves that the stream's new application bytes are a prefix of the
concatenation of these frames, including the four-byte big-endian lengths. A
failed header/body write may have emitted any prefix; a failed flush may follow
an entire frame. Errors preserve the trace and return without a plaintext
fallback. `write_frame` is a general framing helper; the confinement theorem is
about the checked protocol entry points and their packet-origin contracts.

## Received network bytes

The checked stream exposes its cumulative input bytes to the frame reader.
Successful reads consume exactly the four-byte big-endian length and the
returned payload. A truncated header or payload records its actual prefix.
A zero or out-of-range length consumes exactly the header.

For every attempted client receipt, the monitored Nitro client consumes three
frames in order. They contain the approved offer, the responder message in the
established Noise transcript, and the authenticated ciphertext whose digest is
being written. A normally completed server consumes the actual bound challenge,
first Noise message, ciphertext that led to its one allowed producer call, and
the matching digest of its encrypted response. These source theorems start with
the incoming and outgoing byte counts already present on the stream. They use
the single-read contract for TCP/VSOCK described below.

## Native premises

The effects proof consumes these I/O contracts: `read_exact` and `flush` add
no application bytes; `write_all` adds a prefix of exactly its input, and
success adds the entire input. The production [checked stream adapter](STREAM.md)
now proves the retry/short-transfer loops that establish those contracts.
Nitro's `StreamIo` performs one native read/write/flush call at a time; the
returned count, error mapping and no-hidden-output behavior remain premises.
The deployed unbuffered TCP/VSOCK streams must satisfy those narrow contracts.
An arbitrary user-defined or buffered `Read`/`Write` implementation is not
covered merely by implementing Rust traits.

SHA256 implements its declared byte-input/digest relation. Noise, entropy and
evidence adapters implement their separately documented precise contracts;
public evidence and empty-payload handshakes have the stated cryptographic
interpretation. These primitives, the concrete producer, allocator, cancellation
poll and other native adapters must have no hidden output beyond their declared
effects. The compatibility closure-based `serve` entry has no verified inference
or effect-frame guarantee for arbitrary closures. Production uses its concrete
checked producer with the audited descriptor-only cancellation poll.

This trace does not claim secrecy against timing, lengths, scheduling, access
patterns, or physical/OS memory observation. The observer bridge and hardware/OS
premises are in [the confidentiality document](../../docs/observable-confidentiality.md).
Symbolic non-disclosure relies on an explicit cryptographic interpretation; this
module does not prove the computational security of the channel primitives.

## Public transcript reconstruction

`transcript::checked_client_attempt` runs the production connect operation and,
only on success, submits one request using the resulting approval. Its ghost
report records the same policy, challenge and approved transport as the emitted
ciphertext. When a receipt is sent, its input is the incoming authenticated
ciphertext prefix for the validated response. `checked_service` runs the
production server and relates the response to the actual admitted request and
handler invocation. The drivers exist only in the verifier build. [Source](src/transcript.rs)

`report_bytes` reconstructs every application write in a report from the public
challenge, offer, handshake and ciphertext packets. It computes the receipt by
hashing the received ciphertext and emits each four-byte length header in the
production byte order. The public write cut determines the exact final prefix,
including an interrupted header or body, a failed flush and a zero-byte write.
The public simulator takes these packet inputs and the cut. Its input type
contains no application body, transport key or encrypted response status.

`adaptive_public_replay` proves equality of byte histories for any finite poll
budget, any number of invocation/direction lanes, and a scheduler choosing its
next poll from its prior observations. The packet source may react to that same
history. Every attempted poll consumes one unit of fuel, even at exhaustion.
`lane_accounting` separately proves that each fixed stream's delivered bytes
form exactly its prefix in order with a separate cursor for each lane.
`hash_query_budget` bounds the direct renderer by one public SHA-256 query per
poll. The client and service drivers prove the required one-receipt bound for
each report. A protocol-game budget must also charge its own primitive calls.

For any finite distribution of random tapes with nonnegative integer weights,
`packet_observer_reduction` preserves both the accepting weight and total weight
for every scheduler and final Boolean observer. With positive total weight their
ratio is therefore unchanged. A bound for distinguishing the public packet
experiment carries through this framing and receipt computation with zero
additive loss, at the cost of running the adapter. This is a reduction for the
application-write channel of the [security experiment](../../assurance/security-experiment.md).
The packet generator still has to simulate the actual cryptography and public
attestation evidence. The native I/O and hash contracts, release-cut and side
observation extraction, compiled refinement, and platform isolation remain
obligations of the application theorem.

## Checks

Run from the repository root in Bash after bootstrap:

```sh
source scripts/env.sh
bash tee/boundary/verify.sh
python3 tee/boundary/check-effects-proofs.py
cargo test --manifest-path tee/Cargo.toml -p confined-boundary --test effects --locked --offline
cargo test --manifest-path tee/Cargo.toml -p confined-nitro --test observable_writes --locked --offline
```

`verify.sh` checks this executable source with `--no-cheating`.
`check-effects-proofs.py` snapshots the complete boundary source, verifies the
baseline and the framing dependency crate, then checks seventeen changes.
Eleven change a production read, write, handshake or receipt. Six change
ciphertext projection, receipt input, short-write handling, lane selection,
hash accounting or probability weights. Each must produce a failed proof
obligation in the changed file. The verifier stops looking for additional
errors within a failing function. Syntax errors, type errors, timeouts and
solver-budget failures invalidate the run.

`tests/effects.rs` exercises every partial-write offset within a frame and
read/length/flush failures. Nitro's `tests/observable_writes.rs` exercises the
actual server/client adapters, all seven protocol write phases, partial headers
and bodies, and verifies that canary request/response bytes never appear on the
wire. These are regression checks, not substitutes for the proof or evidence of
hardware security.
