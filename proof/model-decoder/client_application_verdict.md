# Client validation and the receipt attempt

For a complete response frame on the selected ARM64 client, the native request effect attempts a receipt exactly when its public open succeeds with the required byte count and its private response record passes validation. The record must have type 2 and all eight bytes of the expected request ID. Status must be 0 through 3. Status 0 allows up to the approved response limit in body bytes. Status 1, 2 or 3 requires an empty body. **A valid nonzero status still causes a receipt attempt.** [Native decision](client_application_verdict.py) · [Production record predicate](../../tee/boundary/src/records.rs)

The native cut starts after a complete frame at `0x3842d8`, for a live unused receive channel, approved maximum at most 61,440 and a frame length from 1 through 61,466. A frame shorter than 26 or longer than the approved maximum plus 26 returns protocol error 4 before open. On the admitted path the caller supplies its established receive key, sequence number zero, empty associated data, the received ciphertext including its tag, and an output capacity exactly 16 bytes smaller. Its private return goes through the original `effects::request` RET at `0x38420c`. The checked request setup also binds the expected ID to the actual request argument and the receive key to the channel retained after request sealing. [Caller and native inputs](client_application_verdict_evidence.json)

| Native outcome | Public receipt | Private effect return |
| --- | --- | --- |
| Authentication fails | No attempt | Channel crypto error 1 |
| Open returns a different count, or the authenticated record fails validation | No attempt | Channel protocol error 2 |
| Valid response, receipt write stops | Attempt, potentially a partial prefix | I/O error 3 |
| Valid response, receipt write succeeds | Four-byte big-endian length 32 followed by the digest of the entire received ciphertext and tag | Authenticated status and exact plaintext record length |

At `0x384344` the native hash receives the original ciphertext pointer and its full frame length. At `0x384350` the request calls the 32-byte framed writer with that returned digest on the same socket. Both writer loops submit exactly the remaining suffix to Linux `sendto` with `MSG_NOSIGNAL`. A positive count advances by its actual value, `EINTR` retries without advancement, and zero or another errno terminates. The proof covers both musl syscall paths and errno values 1 through 4095. The caller proof assumes live separated buffers, ordinary drops and ordinary noncancelled Linux execution. For every admitted encrypted response length, both release profiles now select the client’s native authenticated open and the numerical SHA-256 result for the ciphertext. The CLI's handling of a successful private return is downstream of the cut. [Nonempty response authentication](client_response_open.md) · [Numerical receipt digest](response_digest.md) · [Receipt writer](client_application_verdict_write.py) · [Production client](../../tee/nitro/src/bin/client.rs)

## Protected event source

`apply` takes a reached application lane, ciphertext length, actual private open result, plaintext slice, expected ID and approved maximum. It calls the production `records::validate_response` and drives the existing `Lane::receipt_decision` with the outcome. Strict Verus proves that rejection closes the lane and acceptance frames the already-held digest. The status stays in the private return. Identifying the lane's held digest, expected ID, open result and buffers with this particular native observation requires a matching protected event and ciphertext. The proof supplies the acceptance rule once those values match. [Adapter](client_application_verdict.rs) · [Strict qualification](client_application_verdict_source_evidence.json)

## Replay

The two service profiles select the same complete client executable. The socket tests establish a real session with each profile’s native responder using fixed test entropy, then send response records made with the resulting traffic key. The test peer constructs malformed authenticated plaintexts to exercise rejection. The normal CLI does not generate those malformed records. Each run checks the exact public receipt or its absence and the private return. Across the two profiles, 40 requests include all eight mismatching ID positions, each permitted status, the maximum body, a changed tag and a valid response whose receipt write fails. The encrypted response for these tests is generated independently of the native client. [Socket checks](client_application_verdict_vectors.py) · [Fixture](client_application_verdict_fixture.S)

Run from the repository root with the proof Python dependencies, Verus, a local socketpair, and the binaries and tools identified in the evidence. The source replay is single-threaded and runs all controls against the full crate with `--no-cheating`.

```sh
source scripts/env.sh
python proof/model-decoder/check_client_application_verdict_source.py "$ZDR_VERUS" > /tmp/client-verdict-source.json
cmp /tmp/client-verdict-source.json proof/model-decoder/client_application_verdict_source_evidence.json
python proof/model-decoder/check_client_application_verdict.py "$CLIENT_ELF" "$ORIGINAL_ELF" "$FRAMED_ELF" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" > /tmp/client-verdict.json
cmp /tmp/client-verdict.json proof/model-decoder/client_application_verdict_evidence.json
```

The [numerical receipt digest proof](response_digest.md) covers every admitted ciphertext length at the linked client hash entry and return. The native response decision and its SHA-256 provider therefore refer to the same input slice under the stated call and memory preconditions.
