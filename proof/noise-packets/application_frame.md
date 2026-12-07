# Application frame cursors

The selected service configuration allows a request body of at most 16,392 bytes and a response body of at most 61,440 bytes. The application frame starts with a four-byte big-endian payload length. The receiver checks the header when its fourth byte arrives, then consumes the declared payload before applying the phase-specific length check. For example, a request declaring 16,418 bytes passes the header check and reaches the request-length error only after all 16,418 bytes have arrived. [Configuration](../../tee/nitro/src/config.rs) · [Production frame, request and response operations](../../tee/boundary/src/effects.rs) · [Handshake finisher](../../tee/boundary/src/handshake.rs)

| Receiver phase | Payload length accepted by the frame header | Complete payload length eligible for the next operation |
| --- | ---: | ---: |
| Second handshake flight | 1–48 | 48 |
| Encrypted request | 1–61,466 | 25–16,417 |
| Encrypted response | 1–61,466 | 26–61,466 |
| Receipt for the encrypted response | 1–32 | 32 |

`FrameRead` and `FrameWrite` each have one fixed phase. The reader's `Need(n)` gives the remaining bytes of the header or body. A successful read appends the supplied bytes exactly. The writer's `pending()` exposes the unwritten part of the current header or body. Each successful write returns exactly the newly accepted bytes. Both cursors retain their entire previous prefix on interruption. EOF, a terminal error, zero progress or a transfer exceeding the current request stops a pending cursor at its prior prefix. The length bounds apply to logical wire bytes. Rust allocation capacity and I/O scheduling are outside this model. [Cursor contracts](application_frame.rs)

A ready reader releases its payload exactly once and retains a proof view of the original wire. The application still checks the second flight, opens the ciphertext under the session, or compares the receipt with the digest of the authenticated response. These operations consume the returned payload. The cursor itself accepts arbitrary bytes of an eligible length. The writer models a production sender given an eligible payload. Equating its accepted bytes to the bytes supplied to a particular reader requires ordered byte-preserving delivery between those endpoints.

To replay from the repository root with its Rust and Verus tools, run

```sh
source scripts/env.sh
python3 proof/noise-packets/check_application_frame.py
```

The checker imports the production length codec, verifies both cursor implementations and compiles them with Rust. It checks partitioned transfers, interrupted prefixes, terminal cuts, ineligible lengths and invalid transfer counts. It also checks that the production effect guards and call order match the model and that semantic mutations and clone attempts are rejected. [Runtime vectors](application_frame_vectors.rs) · [Checker](check_application_frame.py) · [Evidence](application_frame_evidence.json)
