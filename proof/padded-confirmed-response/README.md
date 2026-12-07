# Confirming the exact issued padded response

The responder consumes its pending request, seals the supplied original response and writes the resulting checked frame. The writer receives only the ciphertext slice, so it emits one four-byte header, followed by the ciphertext and tag. After the write and flush succeed, the responder passes the same immutable frame to the existing receipt checker. The caller supplies the original response and output storage. It cannot supply an alternative receipt target.

A confirmed return proves that the outbound I/O trace grew by the entire issued frame and the inbound trace grew by the exact 36-byte framed digest of that frame's ciphertext, including its tag. The sealed plaintext contains the supplied original response, validated against the request ID stored in the previously opened request and the issued response cap. The operation clears its plaintext scratch on every return.

A seal rejection leaves both I/O traces unchanged. A failed write or flush may have emitted any prefix, including the full frame, and leaves the incoming trace unchanged. A rejected receipt follows a complete sent frame and may have consumed incoming bytes. Confirmation establishes what the service received. Attributing that digest to a particular client and proving private application delivery requires the corresponding client, network and authentication arguments.

Replay the combined client, server, transport and receipt proof in the pinned verifier environment.

```sh
python3 -B proof/padded-confirmed-response/check.py /graph/applications/exports
```

The verifier controls substitute another receipt target, attempt to read a receipt after a failed write, and skip the frame write.
