# The fixed reader on two retained signed-offer captures

For each [retained local experiment](../observer-reference-offers/public-fixture.json), the compiled [fixed-workspace reader](../bounded-committed-reader/bounded.rs) reproduces every positive observer receive and the final zero-byte receive on its client-facing socket. It uses all seven frames in their recorded order. The exercise checks each of the 16 prefixes, from the initial empty state through the final receive.

Two separate inputs meet at the comparison. The **peer input** uses the Rust generator’s exported signed offer and recomputes the challenge from the selected EIF hash. The fixture peers supply the two flights, request and response, and derive the receipt as SHA-256 of the response. Each payload gets its four-byte big-endian length. The client peer supplies phases 1, 3, 5 and 7. The relay peer supplies phases 2, 4 and 6. Their lifetimes and incoming directions index separate lanes. [Signed generator](../../tee/nitro/examples/verify-public-offer/tests/reference_releases.rs) · [Framing peers](../observer-reference-offers/peers.py)

The **observer input** supplies the recorded socket leg, demand and return count. Replay separately checks the original archive’s ordered calls, measured monotonic brackets and byte commitment. At each positive receive the executable gets only the demand and count; the comparator checks its output against the corresponding slice of the observed incoming frame. The archive has 14 positive receives per profile, followed by one local EOF. Observer send returns participate in the archive commitment. They never enqueue bytes for another socket in this replay. [Observer call validator](../../tee/release/observer_tcp_returns.py) · [Executed comparison harness](../bounded-committed-reader/runner.rs)

The supplied FIFO schedule commits each complete peer frame immediately before the observer’s first receive for that phase. This permits a return-prefix stop with unread payload. A logical half-close on the client-facing lane immediately before the final read admits the recorded EOF. These are explicit **test schedule choices**. The collector recorded its own socket calls. Queue arrival times, peer close calls and kernel backlogs would require separate measurements. The public signing authority, fixed verifier clock and synthetic post-offer exchange retain the [original fixture’s scope](../observer-reference-offers/README.md).

Each profile consumes 1,615 bytes and finishes with empty replay queues. A 1,348-byte capacity per lane and equal-sized output scratch suffice. The 3,230 byte-copy loop iterations are the sum of the committed and consumed bytes. The [receipt](evidence.json) lists each receive-prefix triple as notices, returned bytes, unread bytes. It also records controls for a changed peer offer, wrong route, excessive count, insufficient scratch and ring storage, and EOF without the supplied half-close. These two fixture runs give no production frequency or joint observation law.

## Replay

From the repository root with the pinned Verus toolchain:

```sh
source scripts/env.sh
python3 -B proof/retained-observer-reader/check.py --check
```

The checker reruns the predecessor’s whole strict proof and source mutations, uses its just-built comparison executable, and verifies the two public parent receipts. It needs neither a live socket nor a signer. The signed-offer parent separately exercised Rust verification on the exact retained offers under the local test authority and confirmed rejection under the embedded AWS root.
