# Session handoff from the second Noise flight to the public dummy exchange

The handoff consumes the actual reached second flight. Its saved socket ordinal becomes the owner of both endpoint activations. The approved client finishes with that flight, takes its negotiated caps from the resulting session, and seals the fixed public request inside its own module. The same retained server transport enrolls on that ordinal with those caps. Callers can neither supply an alternative transport or address at handoff nor inject a request or response buffer into the subsequent operations. The sealed request opens phase 3 at offset zero. A truncated second flight yields no request. [Session operations](session.rs) · [Client-side handoff](client.in) · [Handshake](../padded-simulator-flights/README.md)

An addressed read advances the cursor on the stored request. A positive read past the last byte marks completion. Request processing on another socket or before that observation preserves the pending slot, including its cursor, for a later call. Once eligible, a single call consumes the original request slot, even on server rejection. Success begins phase 4 at offset zero, carrying the exact pending client. Receipt processing uses only that object's stored response. Wrong-address, early, and repeated receipt calls emit nothing. Successful delivery writes the framed SHA-256 receipt of the complete response ciphertext. A failed write may expose a prefix. [Activation semantics](../padded-simulator-activation/activation.rs)

For a reached response, `projected` identifies **both** encrypted frames with the worker's alternate roster slots and ties the receipt to the second slot. The actual client and server session, ordered transcript, traffic origin and approved caps are preserved by the handoff. The numerical correspondence requires the actual Noise write witnesses and final key split to match that row, fresh transport state, the roster's adaptive selection of the stock dummy operands, and agreement of numerical and source seals at the reached keys. Keys and numerical witnesses occur only in proof state. [Traffic correspondence](../padded-simulator-traffic/slots.rs)

The theorem supplies pointwise correspondence on the reached paths. A probability bound requires the prescribed joint law of starts, role randomness, transport and I/O failures, schedules and the external simulator. It also requires an addressed dispatcher to preserve the association between logical socket and connection throughout the run. No sampling distribution or success rate follows from the successful cases alone.

Run the checker using the pinned Verus toolchain and the two export directories used by the handshake and activation articles.

```sh
python3 -B proof/padded-simulator-session/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The complete graph includes the original padded provider, client and server, both flight handoffs, and network activation code. Four controls change the responder's socket, accept a receipt from another socket, consume a foreign request, and swap the responder's final key split. [Verification evidence](evidence.json)
