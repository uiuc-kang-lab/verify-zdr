# From a service handler to the client's authorized output

When the client authorizes an output and the service completes its one-request call, the two socket histories can identify which handler invocation produced that output. The theorem takes the complete bytes in each direction for those calls. It proves equality of the individual frames, the Noise session and both handshake flights. With agreement of the two binding hash evaluations and of Noise seal/open for the reached directional traffic, the sole new handler call receives the exact client body. Its completion length equals the length authorized for stdout, and its produced buffer begins with exactly those bytes. The receipt that the server checked equals the client’s hash of that same encrypted response. [Application theorem](response.rs) · [Client result](../attested-client-session/README.md)

## What is checked

The server witness comes from the successful return of `effects::serve`. It identifies the original pre-traffic responder transport, the issued offer, both encrypted records, the successfully opened request, the sealed response and the call added to the application's handler history. Its offer, transport, response plaintext and ciphertext are tied to the server's returned emission report. The checker compares the service function's executable tokens to the ordinary repository source and verifies the added ghost postcondition on all returning branches. [Source staging](stage.py) · [Ordinary service](../../tee/boundary/src/effects.rs)

The client supplies the history of the exact `attested_client_session::authorize` result. The streams may have different initial offsets. After removing those prefixes, the sent and received bytes must match between endpoints in each direction. A four-byte big-endian length prefix and the server’s actual wire-size bounds give a unique sequence of frames. This recovers the receipt, the ciphertexts, the complete offer and both handshake messages without requiring the caller to assign frames to each other. The server's checked deployment fields and the original client approval identify the same responder session. The primitive premise applies to the reached ciphertext and the eligible native plaintext lengths in its direction. The response format and successful client status select the completed prefix of the actual producer buffer.

The result concerns a completed service return and a client capability that authorizes output. An interrupted service receipt read, a removed or substituted relay segment, or a failed client call needs its own account in the full experiment. A deployment must justify the native directional keys, first counters and primitive interpretation, session provenance, the relay behavior it attributes to a trace, and the probability of exceptions. The existing client article covers local receipt flush and the subsequent stdout writer separately.

## Native archive replay

An independent reader reconstructs 66 archived post-approval frames from 986 relay writes across 14 paired ARM64 fixture connections. It authenticates the two directions with the published test inputs, and checks their plaintexts, receipts and endpoint byte counts. The two service profiles each produced `2 + 2 = 4.` on the completed model schedule. The archives also contain cancellation, rejection and crossed-delivery schedules. Six negative controls exercise truncation, substitution or direction errors. These archives begin at an already supplied approval and include five subsequent frame types. A separate Linux development test records a completed response under its in-process authority. Neither fixture is a complete deployment trace with a fresh Nitro offer. [Archive replay](replay.py) · [Native relay evidence](../noise-packets/native_relay.md)

Run the checker from the repository root with the pinned Verus toolchain and Python cryptography.

```sh
source scripts/env.sh
python3 -B proof/duplex-application-response/check.py --check
```
