# Honest-client wire operation

The simulator can now run both sides of one honest wire session. The client calls the production `effects::connect` with its public challenge, configured policy and evidence provider. On success it owns one approved Noise initiator channel. Its application operation takes that handle, the public I/O endpoint and the authorized encoded request-body length. The application-facing Rust method fixes the same `ReceiptHash` used by the production client and returns `Result<(), Error>`. [Client API](dummy_client_wire.rs) · [Verified operation](dummy_client.rs.in) · [Measured responder](MEASURED-PRELUDE.md)

For a length `L` in `8..=min(61440, approved_max_request)`, the client builds the exact canonical dummy request. The eight-byte synthetic ID is zero, the application body starts with `ZNR1` and the big-endian value 1, and its remaining `L−8` bytes are spaces. The real `effects::request` constructs the nine-byte record header and seals the `L+9` bytes on the approved sending key at nonce zero. The complete framed request has `L+29` bytes. An inadmissible length returns a protocol error before any application write. The simulator has no input for the real request ID, body, status or answer.

**Trace property.** For every combination of short reads, partial writes and failed flushes allowed by the production I/O contract, the new outgoing bytes are a prefix of the encrypted request frame, or that entire frame followed by a prefix of the 36-byte receipt frame. Emitting receipt bytes requires a complete incoming ciphertext whose authentication succeeds on the original approved channel's receiving key. The decrypted response must pass production role, synthetic-ID, status and approved response-length checks. Its digest is SHA-256 of the received ciphertext, excluding the wire-length prefix. A successful return writes the entire request and receipt. The simulator discards the opened record, including any authenticated error status and body.

The verifier rechecks the production connection, send, receive and both concrete transport implementations with stronger specifications for exact successful output and receive-key preservation across a send. Their executable bodies are unchanged. This relates response authentication to the actual pre-send channel even when multiple sessions have identical public parameters. Only successful approval and handshake completion return the consuming Rust handle. Its transport stays private. The Verus theorem uses the hash and Noise primitive contracts. The executable facade binds the production SHA-256 implementation and the pinned Snow dependencies. Four compile-negative cases check attempted reuse, raw-state access, submission of a real ID, and extraction of a private response. [Checker](check_dummy_client.py)

**Interoperability.** The compiled fixture runs 33 fresh local Noise sessions using production ChaChaPoly, Curve25519 and SHA-256 over Linux pipes. The measured responder checks the request for its canonical dummy content. A separate peer uses the production server handshake to create correctly authenticated records with a wrong ID, an invalid status and a valid error status. Tests also cover a damaged tag, a response replayed across fresh sessions, lengths at the 8-byte minimum and 61,440-byte maximum, rejection during approval, short request/response/receipt delivery, and flush failure after a complete frame. The observer independently hashes the response ciphertext and checks the exact receipt bytes delivered. [Runtime fixture](dummy_client_vectors.rs) · [Recorded replay](dummy-client-evidence.json)

The test issuer returns a binding marker and the test verifier maps it to local claims. Deployment evidence still has to establish authentic issuance, policy inputs, fresh protected setup, and the probability law for real and simulated observations. The ideal functionality separately owns its actual private request and result. This component specifies the wire exchange and its completion or failure.

The shared scheduler can now give the ideal responder its body length after a registered source writer accepts byte four of the public response header. Short writes and interruptions cannot issue that permit early. Before then, the negotiated maximum determines how many header bytes the simulator can generate from the public profile alone. [Completed public header](scheduled_ideal_release.md) · [Prefix fixed by the approved limit](public_response_header.md)

## Reproduce

Use the registered Verus toolchain and the offline Rust registry. The command creates an isolated temporary Cargo target and checks its resolved packages against the production lockfile.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_dummy_client.py
```
