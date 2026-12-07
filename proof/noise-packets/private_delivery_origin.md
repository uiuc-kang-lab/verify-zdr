# From the live encrypted exchange to the private completion event

For a submitted private account whose receipt has flushed, the live request and response records determine which result the account returns. If the two addressed sends faithfully seal their named records, and the service and client open those exact ciphertexts in order, `Account::deliver` returns `Qualified`. The private ledger appends exactly one permitted `Complete` for that grant, submitted body, returned record, original handler, actual output buffer, completion status and response limit. The result uses the existing pair, scheduler, encoder and handler invocation. [Delivery theorem](private_delivery_origin.rs) · [Evidence](private_delivery_origin_evidence.json)

A successful `Account::submit` remembers its actual application query position and typed request event in ghost state. The account retains the exact privately submitted body. The journal starts empty at admission. If its request-send slot is empty and this send returns ciphertext, the new slot names this particular submission. Other-seat operations can extend the shared query tape while preserving the submission and populated origins. The chronological condition checks that submission event, grant address, directions, and the order of all four real application queries. [Journal and addressing](live_record_origin.rs)

The protected server retains the specific request bytes it opened and the record the production encoder selected. In the checked handler, `last_observed` reads the observation already saved at the invocation. The strengthened handler postcondition links that observation to the actual input, output buffer and completion. The verified preparation operation relates those same values to the selected response. The shared-conversation invariant keeps the observation attached to the service endpoint and the validated response attached to the pending private result as both owners continue through the scheduler. Exact-ciphertext correctness then identifies the handler’s input with the account’s submitted body and identifies the privately returned record with that selected response. Valid error statuses retain the encoded header-only form. [Endpoint invariant](private_delivery_origin_endpoint.rs) · [Production encoder](../../tee/boundary/src/composition.rs)

Delivery requires a submitted, matching grant whose receipt has successfully flushed. A failed receipt flush withholds the private result. Under the primitive’s honest sealing and opening laws, every actual `Unmatched` return implies at least one of the following.

* The submitted port, required live origin, address or query order fails the chronological check.
* One of the two sends fails its source comparison. The comparison checks the seal’s length domain, the actual backend operand against the named source record, and the emitted ciphertext against the source seal. Record release submits the handler-selected record. Length release submits the protocol’s public dummy record, which can differ.
* The enrolled service or client successfully opened a different ciphertext at the same directional key, nonce zero and empty associated data.

This classification gives no probability bound for accepting such a different ciphertext. A computational authenticity bound must account for the key distribution, exposure, correlations and other encryption queries. For an opaque backend, equality with the enrolled source seal also remains an explicit comparison. [Primitive assumptions](source_transport_handoff.rs) · [Record origins](live_record_origin.md)

## Replay

The checker verifies the composed boundary, scheduler and concrete inference producer. It also compiles and runs the ordinary Rust/Snow interleaved private-account fixture. That fixture exercises successful result delivery, an authenticated length-mode mismatch, wrong-address registration, and early or failed receipt flush. Targeted verification mutations exercise the submission position, saved handler observation, response source comparison and unmatched-return classification. [Checker](check_private_delivery_origin.py) · [Interleaved schedules](ideal_port_events_vectors.rs)

```bash
source scripts/env.sh
python proof/noise-packets/check_private_delivery_origin.py > /tmp/zdr-private-delivery-origin.json
cmp /tmp/zdr-private-delivery-origin.json proof/noise-packets/private_delivery_origin_evidence.json
```
