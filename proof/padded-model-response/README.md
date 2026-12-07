# Model-authorized padded responses

The checker builds the qualified padded endpoint, then stages the specialization inside the actual producer crate. The endpoint therefore invokes `Producer::invoke` through its checked handler interface. The proof can use the concrete producer's closed authorization predicate and its pre-call weights and shape. It requires a ready producer and the issued public request limit bounded by 61,440 bytes.

`process` recovers the request from the authenticated padded ciphertext, invokes the producer on exactly its original application body, and preserves its actual last call. The selected original response satisfies `confined_producer::permitted_response` for that request, the reached weights and shape, the full cap-sized private output buffer, and the observed completion. A successful in-cap completion carries the selected output prefix and status zero. Rejection, cancellation and failure yield their respective statuses and empty bodies. If the generic encoder is asked to encode an over-cap completion, it produces the canonical empty failure response. Refusal before invocation appends no model call.

`answer` passes the selected original record directly to the issued responder's checked padded sender, then clears the caller-owned plaintext buffers. A sealed result is a full framed ciphertext containing that model-authorized record. Its nonce-zero seal uses the reached pending responder's send key. The same pending witness carries the authenticated request, retained ID and extended receive log, and has the original session, endpoint and transcript. The generic exported handler contract does not separately guarantee equality of the send-key bytes before and after opening the request.

The qualifier imports pinned boundary, inference and standard-specification compiler exports. It uses the original producer source and makes two inherited, proof-only handler defaults explicit for the extended boundary trait. They record an empty auxiliary callback trace and impose no extra measured-status predicate. The real cancellation callback, model executable and `permitted_response` remain unchanged. This proof establishes authorization of reached results. It does not establish a distribution of weights, execution or cancellations, successful sealing on every call, release-image identity, network transmission or private client receipt.

Replay in the pinned verification environment with the lower graph's compiler exports.

```sh
python3 -B proof/padded-model-response/check.py /graph/applications/exports
```

Three negative controls alter the cancellation status, substitute a different weight vector, or classify a failed seal as a sent response.
