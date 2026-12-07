# Stopped response reads on the approved client

The consuming `PaddedAwaiting::read_and_deliver::<I,D>` method sizes the response frame using the response cap retained by the approved handshake. Its only public inputs are the I/O object and caller storage. It clears private scratch and destination before reading. A wire buffer whose length differs from the approved response cap plus 34 bytes is rejected without consuming input or emitting output.

A stopped transport read consumes exactly a strict prefix of the final wire buffer, including the possibility of an empty prefix. It emits no receipt and releases no private result. A complete read consumes exactly the whole caller-sized frame, then passes that same frame to the pending client's checked delivery method. An authentication, record validation or receipt-write failure leaves the release buffer clear. If the receipt write stops, it can emit a prefix of the receipt for the received ciphertext.

A delivered result contains the canonical status and original-record byte count. The proof ties those bytes to the nonce-zero authenticated open, the approved response cap and the retained request ID. The outgoing trace grows by the full framed digest of exactly the received ciphertext. The unused release-buffer suffix and the full plaintext scratch are zero. The method accounts for the trace at each return; eventual arrival, I/O scheduling, hash provenance and deployment behavior remain separate.

Replay in the pinned verification environment with the lower graph's compiler exports.

```sh
python3 -B proof/padded-client-read/check.py /graph/applications/exports
```

The controls size the frame without its outer header, attempt delivery after a stopped read, and preserve stale bytes in the caller's private destination.
