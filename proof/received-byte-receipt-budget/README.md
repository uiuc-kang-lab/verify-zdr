# Charging public receipt work to actual receiver reads

The public receipt simulator can derive its ciphertext-body budget from the stream handles it reads. At every finite stopping prefix, let R be the sum of the increases in the addressed streams’ received-byte cursors since enrollment. Let H and B count header and ciphertext body bytes admitted by the retained receipt bank, c count successful enrollments, P count first digest calls and X count bytes passed to those calls. The verified receiver establishes

- R = H + B and X ≤ B.
- Every paid digest accounts for four actual header bytes and at least 26 actual ciphertext bytes. Thus P ≤ min(c, floor(R/30)) and X ≤ min(R−4P, 61,466c).
- The standard SHA-256 compression-block count Z is at most min(961P, floor((R+68P)/64), floor(R/30)). The bank can emit at most min(36c, floor(6R/5)) receipt bytes.

The bounds in R alone are sharp. For the minimum 26-byte body, 30 returned bytes pay for one compression and permit all 36 receipt bytes. For bodies of at least 56 bytes, the SHA padding bound 64Z ≤ n+72 for one digest implies 30Z ≤ n+4. A 56-byte body needs two compressions after 60 returned bytes. The fixture also checks these boundary lengths through the compiled receiver.

These inequalities apply even when some completed frames reach only a four-byte receipt header and other connections stop after a partial response. They hold for every choice of the next registered connection, read-buffer size, publication attempt, accepted publication length and stop. The bounds use logical hash calls and standard compression blocks. A workload-wide cap on R or c, machine time and empirical primitive advantages still require independent evidence.

## Receiver and proof

One registration moves a stream into a stable slot keyed by the original lifetime and attempt address. Registering a duplicate leaves the existing state intact. The bank’s read-only demand accessors use its existing header count and capture lengths. A pump on a live slot with a nonempty scratch buffer calls the production Raw interface once, with capacity capped at the exact remaining header or body demand. Only the returned prefix of that buffer can enter the bank. The caller can request another pump after an interrupted read. A zero return for a positive demand, an error or an explicit stop closes that lane. An invalid length stops after its four-byte header, and a finished body causes no further read. Other enrolled connections remain available.

A successful read of n bytes increases R by exactly n. Every other result leaves R unchanged. At each address the complete received history equals its actual pre-enrollment history followed by that row’s captured header and body. This per-address identity proves the aggregate equality without assuming disjoint caller-supplied byte slices. The native premise is the project’s original one-call Raw contract for the enrolled stream. Projecting the result onto an external socket history still requires the correct connection and response-phase boundary, and a faithful observation of that receiver. Bytes merely offered by a relay, bytes still queued at either endpoint and wire-layer retransmissions have different units. The observer implemented here is an optional simulator reader. The existing deployed client calls its own checked framing reader. [Receiver](receiver.rs) · [Production stream contract](../../tee/boundary/src/stream.rs) · [Ordinary transport adapter](../../tee/nitro/src/protocol.rs) · [Parent bank](../metered-receipt-bank/README.md)

## Executed evidence

The checker uses the six retained paired-client acquisitions from QEMU Max and Cortex-A53. For each connection it checks the source guest’s independently recorded total successful receive count less its 52-byte handshake read. The two completion orders give 72 response-phase bytes across the pair (8 header, 64 body) and two hashes of 32 bytes each. The half-close run gives 71 response-phase bytes (8 header, 63 body). Only the completed sibling hashes its 32-byte body.

For each acquisition the checker also runs the verified receiver against two new local Unix stream pairs using the original StreamIo implementation, extracts receipt bytes with host OpenSSL and compares them with the archived peer reads. Varying scratch sizes split both headers and bodies. On a complete frame a five-byte trailing marker stays available on the same socket after the receiver finishes. A separate ordinary scripted reader exercises interruption and connection reset. The source guest totals come from the archived native runs. The fresh runs exercise the simulator on local streams. The archive supplies public inputs and these counts describe only those runs. [Archive](../paired-socket-prefix-projection/README.md) · [Fixture comparison](socket_cases.py)

## Replay

From the repository root with its pinned Verus and Rust toolchain and a host with OpenSSL and Unix socketpairs, run

```sh
source scripts/env.sh
python3 -B proof/received-byte-receipt-budget/check.py
```

Use `--root /path/to/full/checkout` for a sparse worktree. The focused strict crate retains the original raw trait, word and hash interfaces, capture and addressed bank implementations. The checker verifies the frozen parent sources, production boundary tree, verifier and compiler identities before compiling the ordinary adapter and exercising semantic mutations. [Evidence](evidence.json)
