# From a successful client handshake to the first application exchange

The selected ARM64 initiator returns a 304-byte Established value from `effects::connect`. The authenticated Split result places T1 at offset 0, T2 at offset 32, and the cipher object and vtable at offsets 176 and 184. Both directions are initially unused. On a successful application request, the client seals with T1 and keeps T2 and the original eight-byte request ID in Awaiting. It reads the response on the same borrowed TCP socket and calls the public open with T2. Both calls use nonce zero and empty associated data.

| Original client location | Property checked |
| --- | --- |
| `main` calls `connect_nitro` at `0x38a8ec` and `protocol::request` at `0x38aa98` | Both borrow the TCP socket in the same stack slot, at offset 412. The selected successful connect return, including both traffic keys, reaches the request wrapper through the actual moves and copies. |
| `protocol::request` calls `effects::request` at `0x38a104` | X0 holds the socket borrow, X1 the 304-byte channel, X2 the ID, X3 and X4 the body and length, X5 and X6 the private record and length, and X7 the ciphertext destination. The original CLI supplies eight zero ID bytes from the read-only location `0x22dd30`. |
| `effects::request` calls the public seal at `0x3840b0` | The plaintext is byte 1, the eight bytes from X2, and the entire body. An induction covers the 16-byte copy loop and the final bytewise loop for every admitted body length. The caller marks the send direction used. |
| `Primitives::seal` at `0x5138c8` calls Snow encrypt at `0x5149b8` | The original vtable key setter installs T1, encrypt receives the private record and its exact output capacity, and the same key slot is then cleared. Only a returned ciphertext length of body length plus 25 passes the adapter assertion. |
| Request and response socket loops | The client presents a four-byte big-endian length and the encrypted bytes to Linux sendto on the original descriptor. Both recvfrom loops use that descriptor. A short positive transfer advances by the exact returned count. EINTR retries the same suffix. A zero or terminal errno reaches private I/O error 3 and cleanup. The last write goes directly to response-header setup. In this linked TCP implementation flush adds no syscall or further error branch. |
| Complete response at `0x3842d8` and public open at `0x5137d0` | The 312-byte Awaiting value contains the caller’s ID at offset 0 and T2 at offset 40. The call consumes the receive direction, supplies T2, the original cipher object, the received ciphertext and its exact plaintext capacity. The previous native result determines the tag verdict and successful plaintext at `0x3857a0`. |

The generic request entry enforces the negotiated request limit and the 61,440-byte implementation bound. The pinned predecessor handshake used a 16,392-byte request limit and a 61,440-byte response limit. The resulting encrypted request is 25 through 61,465 bytes. The response frame reader initially admits 1 through 61,466 bytes. Public open requires at least 26 and at most the negotiated response maximum plus 26.

The caller proof assumes successful construction, disjoint live allocations, ordinary AAPCS64 returns for the summarized Rust helpers, and successful prompt reads, encoding and cleanup. It begins with the separately verified selected client’s authenticated Split. The socket proof assumes an uncancelled Linux call, ordinary ordered-prefix transfer and the continued lifetime of the descriptor. It establishes local descriptor and byte provenance. Relating a received frame to a particular remote sender requires session and delivery correspondence.

The native handoff identifies the exact request encryption inputs, destination and reported length. Its numerical ciphertext value depends on the original nonempty Snow encrypt provider. The incoming numerical open and protected receipt decision have separate accepted evidence. The six Split statement fingerprints, eight incoming-open fingerprints and the earlier two-profile native observations are bound by the checker. The new handoff runs 82 symbolic cases with Z3 and Bitwuzla and rejects 11 instruction changes. [Client response open](client_response_open.md) · [Client verdict and earlier socket executions](client_application_verdict.md)

## Replay

With the pinned ARM64 client, Python Triton and Capstone on the import path, run from repository root

```sh
python3 proof/model-decoder/check_client_transport_handoff.py "$CLIENT_ELF" > handoff.json
cmp handoff.json proof/model-decoder/client_transport_handoff_evidence.json
```
