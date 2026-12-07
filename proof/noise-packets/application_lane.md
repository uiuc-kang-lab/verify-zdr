# Application traffic on one connection

A lane binds one client attempt or responder epoch to its side, identifier and handshake classification. The surrounding scheduler starts a client lane after its first flight has been written and flushed. A responder lane starts with the second-flight bytes returned by the backend. A responder whose first flight did not match can expose that reply. It closes after flushing the reply. [Lane contracts](application_lane.rs) · [Scheduler](application_scheduler.rs)

| Completed input or write | Next event |
| --- | --- |
| Client receives a 48-byte second flight | Submit the first 32 bytes as the key and the final 16 as the tag on this attempt. A successful finish allows request configuration. |
| Client writes its encrypted request | A successful flush opens the response reader. |
| Server receives a complete eligible request | Submit the ciphertext to this epoch's receive port. Its silent result leaves the lane waiting for a separately authorized response configuration. |
| Server writes its encrypted response | A successful flush opens the receipt reader. The server retains the ciphertext payload, including its tag. |
| Client receives a complete eligible response | Submit the ciphertext to this attempt's receive port. A released digest waits for an external receipt-attempt decision. A positive decision frames that exact digest for writing. |
| Server receives a 32-byte receipt | Finish successfully exactly when the body equals the digest of the retained response ciphertext. |
| Client writes its receipt | A successful flush completes the client lane. |

Every completed write awaits an explicit flush. A failed flush closes the lane. A partial write returns exactly the newly accepted prefix of its current header or body. An interrupted transfer preserves the cursor. The receive and send contracts identify the game input and output on the addressed lane and preserve the first-flight histories. Each operation triggers at most one application call. Between events a client lane holds at most 61,470 logical packet bytes and a responder lane at most 122,936. The latter bound counts both the framed response and its retained ciphertext. The storage theorem concerns logical packet data in the lane. Allocator capacity, caller buffers and the game's storage have separate accounting. [Frame cursors](application_frame.md) · [Traffic backend](traffic_backend.md)

The lane receives protected send configurations and receipt decisions as inputs. A deployment correspondence must link each such input to the relevant authorized completion or reached client validation. The client compares its record identifier and validates the opened response in the production effect before attempting a receipt. The independent matching-receipt result relates that event to a particular native response under its origin premises. The service frame certificate identifies the ciphertext presented to the linked writer in both qualified service ELF images. The lane checker verifies the source and image identities shared by these references. [Production effects](../../tee/boundary/src/effects.rs) · [Matching receipt](../model-decoder/APPLICATION-RECEIPT.md) · [Service response writer](../model-decoder/RESPONSE-FRAME.md)

The service digest is parameterized by the supplied hash implementation. Instantiating it with the deployment's SHA-256 implementation and connecting the actual endpoint streams are separate obligations. The theorem concerns packet bytes, reaching a protocol state and local stream acceptance. On a completely read receipt of length 1 through 31, the production service computes the response hash before rejecting the receipt length. The lane closes at that cut without invoking the hash. The two produce the same terminal packet behavior there. A timing observation could distinguish them. [Production receipt check](../../tee/boundary/src/effects.rs)

Run from the repository root using its pinned Verus tools.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_application_lane.py > /tmp/application_lane_evidence.json
diff -u proof/noise-packets/application_lane_evidence.json /tmp/application_lane_evidence.json
```

The checker replays 142 Verus items, including the staged first-flight, application backend and production length codec dependencies. Five independent mutations must each fail a postcondition in the named lane method. They hash the receipt itself, invert the attempt decision, send a response to the request port, drop the pass-through flag on a response send, or invert flush success. Each control replays the complete crate with `--no-cheating`. [Checker](check_application_lane.py) · [Recorded evidence](application_lane_evidence.json)
