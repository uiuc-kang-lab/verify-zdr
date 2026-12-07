# Source transport-key handoff across resident Noise peers

The checked constructor starts two independently owned instances of the production fixed-profile NK engine. It imports the responder's static secret into its own provider, supplies its public key and the common 32-byte binding to the initiator, and feeds each emitted 48-byte flight unchanged to the other endpoint. A responder can fail to generate a key or produce its response. Following a successful response, the proof derives that the initiator accepts the second flight.

The earlier agreement theorem established common session, role and byte transcript for completed endpoints. The single-channel packet theorem identified that endpoint’s cipher and nonce. The new construction derives the relationship between the two live channels. [Completed peer agreement](../../tee/boundary/src/agreement.rs) · [Channel packet operations](../../tee/boundary/src/noise_nk.rs)

At each flight, DH symmetry lets the reader reconstruct the writer's shared input. The source HKDF functions therefore compute the same chaining and encryption keys. Same-key AEAD inversion authenticates the empty handshake payload under the same associated data. Uniqueness of the checked packet-processing schedule identifies both resulting transcript hashes and chaining keys. The two production finishers split that last chaining key in opposite orders. A fresh pair has matching session and transcript, four zero counters, client send equal to service receive, and service send equal to client receive. Its consuming handoff returns the concrete channels.

The pool owns a vector of these independent states. The checked finite-schedule driver records a state sequence for every supplied command, including out-of-range IDs and commands issued in a disabled phase. Each transition updates at most the addressed slot. First flight, second flight, request ciphertext and response ciphertext can each remain pending while another slot advances. In each direction, delivering the emitted ciphertext to that slot returns exactly its originating plaintext. A different accepted input yields only the plaintext from the selected receiving key's AEAD open. Each direction is consumed at most once. Moving a fresh pair out of a resident slot closes that slot.

Moving a fresh pair out through this interface allows its owner to run the production `composition::send_request`, `composition::serve` and `composition::receive_response` routines. For every successful delivery it establishes these facts together.

- The request wire bytes encrypt exactly `01 | ID | body` under the client's originating key at nonce zero. The server opens exactly that record.
- The handler history increases by one call with precisely the caller's body. Its selected output and completion determine the response record.
- The response wire bytes encrypt exactly that response record under the server's originating key at nonce zero. Client authentication and ID/status validation return the same record.

The primitive premises are 32-byte public and hash outputs, DH symmetry on honest secret/public-key pairs, and same-key, zero-nonce AEAD inversion on the supported domain with unchanged associated data. The theorem permits independent generation failure. The application composition specifies successful returns. It establishes record provenance for the exact delivered honest ciphertext. Uniqueness of seeds, probabilistic authentication for modified packets, attestation, client measurement, erasure, timing and a deployed binary's equivalence to the source require separate evidence.

The verifier stages contract strengthenings on the original source. Both finishers expose fresh channel flags, the responder existential carries a 32-byte honest witness, and the initiator's acceptance condition is exact. One proof relates concrete one-use flags to counters. A sender preserves its independent incoming-packet relation, including through the generic and guarded transport interfaces. Verus checks all those obligations against the production bodies. The original boundary and the frozen release evidence are inputs.

## Replay

Run these commands from the repository root with the repository toolchain and Cargo dependencies available.

```sh
source scripts/env.sh
python proof/noise-packets/check_source_transport_handoff.py > /tmp/source_transport_handoff_evidence.json
diff proof/noise-packets/source_transport_handoff_evidence.json /tmp/source_transport_handoff_evidence.json
```

The full boundary and all three handoff modules undergo strict verification. Four focused mutations challenge the second flight, receiving endpoint, addressed update and delivered response bytes. Erased Rust runs the unchanged `tee/src/noise.rs` adapter with vendored Snow and deterministic test entropy. An independent Python X25519/SHA-256/HKDF/ChaCha20-Poly1305 reconstruction checks eight handshake packets and six application ciphertexts across four interleaved enrollments sharing the static key and binding. The fixture also exercises wrong-slot delivery, disabled and repeated operations, absent slots, and one-shot movement into the production record path.
