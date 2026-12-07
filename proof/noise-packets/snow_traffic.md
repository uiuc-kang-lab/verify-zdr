# Snow replay of addressed application traffic

The host fixture runs the compiled multi-session scheduler with the vendored Snow implementation of `Noise_NK_25519_ChaChaPoly_SHA256`. A separate Python implementation reconstructs each expected handshake flight, ciphertext and SHA-256 receipt from the fixture inputs using X25519, HMAC-SHA256 and ChaCha20Poly1305. The checker verifies the selected registry packages against the application lockfile and binds the staged backend to its verification evidence. [Checker](check_snow_traffic.py) · [Replay evidence](snow_traffic_evidence.json)

The game retains a client handshake per context and attempt and a responder transport per context. Each endpoint spends counter zero once in each direction. In the real arm, both sends encrypt the supplied record. In the alternate arm each send chooses the supplied record when its own `use_original` flag is set and otherwise encrypts the direction-specific equal-length dummy. The tests exercise all eight combinations of the shared arm and the two flags. Each combination interleaves two conversations with the attempt order reversed relative to the context order. [Snow fixture](snow_traffic.rs) · [Interleaved schedules](snow_traffic_vectors.rs)

The framed scheduler also runs one honest application conversation and two length-only conversations, one in each game arm. Each uses partial reads and writes, interruptions and flushes, including the receipt written by the client and checked by the service. The length-only sender supplies only the plaintext lengths and the simulated client checks the synthetic zero ID. In the honest conversation the service takes the response ID from the opened request and the client checks it against the ID it retained. [Framed schedules](snow_traffic_scheduler.rs) · [Record checks](../../tee/boundary/src/records.rs)

The packet game releases the digest of an authenticated response ciphertext. The application additionally validates the record type, response ID, status and length before its client writes a receipt. A fixture with a valid AEAD tag and a different response ID reaches the private decision and emits no receipt. A modified response tag stops the client before that decision. A modified receipt stops the service at its comparison with the digest of the retained ciphertext. Responder receive is silent for both successful and failed authentication. The honest service supplies a send event after validating its privately opened request. [Game ports](traffic_backend.md)

All keys are deterministic public fixtures and each prologue encodes a fixture context number. The record bytes and private decryption observations are supplied by the test harness. The fixture covers protected responder contexts and selected inputs, with successful application handling and ordered delivery supplied by the schedule. Extending these results to all protocol executions requires the remaining event-source, binary-refinement and deployment proofs. The host replay supplies interoperability evidence for the formal scheduler. [Verified scheduler](application_scheduler.rs)

To reproduce the evidence with the repository's Rust toolchain, a populated application Cargo cache and Python's `cryptography` package, run

```sh
source scripts/env.sh
python3 proof/noise-packets/check_snow_traffic.py > /tmp/snow_traffic_evidence.json
diff -u proof/noise-packets/snow_traffic_evidence.json /tmp/snow_traffic_evidence.json
```
