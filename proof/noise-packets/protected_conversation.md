# Protected request, response and private delivery

A single protected conversation owns the scheduler, the client’s authenticated receiver and a service endpoint containing its authenticated receiver and handler. The handoff checks that the selected attempt is waiting to send its request, that the responder is waiting for a request and that the original query driver registered this attempt under the selected responder context. The private owner fixes the request ID and both size limits at handoff. The constructor requires the two transports to have the appropriate endpoint roles and to agree on session and transcript. Identifying these private transport states with the physical connections, selected game keys and correct counters remains a handoff premise. [Joint interface](protected_conversation.rs) · [Enrollment lookup](protected_conversation_context.rs)

The owner constructs the request record from its retained ID and private input. To send a response, the service consumes the exact body of its ready request frame, opens it, validates the request and calls its handler. A service game send requires the record authorized by that completion or its authorized equal-length substitution. The sealed wire controller supports ordinary I/O and service receipt checking. It cannot submit a raw responder send, dispatch a protected request or response, decide to emit a client receipt, or access the owner’s record. [Service permit](response_authority.md) · [Runtime schedules](protected_conversation_vectors.rs)

The client copies the payload from its own completed frame and submits that ciphertext to the game. When the game offers a receipt, it opens those same bytes with its private receiver. The production parser checks the resulting length, response tag, retained ID, status and limit. Only an accepted record arms the receipt writer. The private owner retains the validated record and status. The controller’s wire operations return public I/O results. [Client verdict](../model-decoder/client_application_verdict.md)

The owner’s consuming `deliver` operation returns the private record only after all 36 receipt bytes were written and the client’s final flush succeeded. A failed final flush withholds delivery even when the full receipt frame was written. A valid nonzero status can be delivered after a successful flush and has a ten-byte header-only record. The caller can abandon the conversation by consuming the ticket early. Successful delivery depends on the client’s local receipt flush. Service-side receipt acceptance is a separate event. [Private ticket](protected_conversation.rs) · [Replay evidence](protected_conversation_evidence.json)

The replay checks the production boundary, staged scheduler and protected interface with strict Verus. It tests a successful response, a valid nonzero status, a bad request tag, a bad response tag, a validly opened record for the wrong ID, and both missing and failed final flushes after 36 written bytes. A two-connection negative control supplies a ready responder from a different enrolled context. The ordinary Rust fixture uses an inspectable game, deterministic test transports and a six-byte handler result. The native parser and computation inside the borrowed transport and handler have their own proof boundaries. [Source checker](check_protected_conversation.py)

From the repository root, reproduce the evidence with the pinned toolchain.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_protected_conversation.py > /tmp/protected_conversation_evidence.json
diff -u proof/noise-packets/protected_conversation_evidence.json /tmp/protected_conversation_evidence.json
```
