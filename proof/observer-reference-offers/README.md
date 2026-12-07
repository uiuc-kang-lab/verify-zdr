# Measured reference offers through the TCP return collector

For each of the two [reference release profiles](../../assurance/evidence/reference-release-profiles.json), this exercise connects three checks on the same public bytes.

1. The existing [reference-offer generator](../../tee/nitro/examples/verify-public-offer/tests/reference_releases.rs) signs an ES384 COSE document for each profile with one ephemeral test authority. It verifies both offers and exports the exact public ZTO1 bytes and receipts. The checker compares the signed measurement, report data, challenge, responder, packaged policy, service, client, model, tokenizer and EIF identities with the existing [measured-offer receipt](../measured-reference-offers/evidence.json). It reuses that receipt’s full-size artifact measurement.
2. A synthetic client and upstream peer exchange those challenges and offers over two real loopback TCP connections. The [ordinary TCP observer](../../tee/release/observer_tcp_returns.py) launches the fixture child, verifies the accepted socket belongs to that process, and measures its own socket returns. Replay checks the ordered BE32-framed byte slices, directions and monotonic call brackets for all seven phases and the final local receive of zero bytes. For the signed offer, its return counts sum to the four-byte header and complete payload received from the upstream socket, and to the entire frame sent on the client socket. Changing a single signature octet while preserving the frame length invalidates the original return-trace commitment.
3. A test-only Rust target reads the observed challenge and offer. It independently obtains the fixture trust anchor from the generator’s previously verified original export. Both profiles use that same anchor. The unchanged [approval routine](../../tee/nitro/examples/verify-public-offer/approval.rs) calls the normal client approval path and returns exactly the generator’s receipt for each captured offer. The opposite policy fails. The embedded AWS anchor rejects the certificate path for each captured document at the same verification time.

## Replay

On a Linux host with the repository Rust dependencies available, run from the repository root. The checker creates a temporary Cargo workspace with the original sources and one additional test target. It needs loopback TCP, access to the fixture child’s socket descriptors in procfs, and space for a Rust test build. The original client and service executables stay out of this test process.

```sh
source scripts/env.sh
CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 OPENSSL_NO_VENDOR=1 \
  CARGO_TARGET_DIR="${TMPDIR:-/tmp}/zdr-observer-reference-target" \
  python3 proof/observer-reference-offers/check.py --check
```

To compare a newly produced full-size qualification, add `--qualification /path/to/qualification-pair.json`. Both profiles’ service, client, model, tokenizer, EIF, boot-component and PCR identities must match the archived exercise.

The default check first replays the exact [retained public pair](public-fixture.json), then creates and checks an independent pair. The retained file includes each generator’s public export, seven observed frames, socket return counts and clock readings. It contains only public fixture data and signatures. Use `--retained-only --check` for the exact pair without opening sockets or generating a new signing authority. Use `--record-fixture NEW.json` to record a fresh pair to a new file.

Use `--run-details NEW.json` to retain the public document and signer hashes, observed byte counts and socket-call commitments from a particular run. Fresh certificates, signatures, socket segmentation and monotonic times can vary. The stable [receipt](evidence.json) records the invariant checks and source hashes. Each replay signs fresh offers for the deterministic profiles, challenges and responders. Historical ephemeral certificate bytes are outside the archived parent receipt.

The fixed verifier time, 1790000000, comes from the signing fixture. The observer uses actual local clocks for its socket calls. The post-offer flight, request, response, receipt and stdout use synthetic framing fixtures. This exercise establishes a byte-identity join at the signed-offer boundary. A live session with a pinned release client would additionally need an operator-authorized release, fresh evidence under the embedded AWS root, a reachable service and the archived observation from that client. The exercise supplies no Noise session, inference execution, peer receive queue measurements, or production authorization.
