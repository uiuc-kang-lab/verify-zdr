# Approved padded client session

An experimental method on the original client's `Established<Channel<P>>` takes an eight-byte request ID and a body. It constructs the original request envelope and calls the checked padded sender using the request cap stored by the approved handshake. The full wire frame is exactly the approved request cap plus 33 bytes. Both caller-owned plaintext work buffers are cleared on return.

A successful send transfers the channel into a privately constructed `PaddedAwaiting<P>`. Its proof links the same approval, client endpoint, session key identifier, transcript, request ID and original record to the first and only send in the channel log. The pending value stores the approved response cap. Its consuming `deliver::<I,D>` method accepts the receipt I/O object, frame, scratch and output storage. It draws the response cap and ID from the pending state. A successful release comes from a nonce-zero authenticated open, contains the retained ID and an existing canonical status, and uses a wire frame of exactly the approved response cap plus 34 bytes. The returned count covers the original response record, including its ten-byte header. The method returns private status and length only after writing the full 36-byte receipt frame containing the hash of the received padded ciphertext. A stopped receipt write can emit a prefix and returns no private release. On rejection, scratch and the whole release buffer are cleared.

The checker stages the repository's original client and server state machines, the qualified padded configuration preimage, and the checked channel operations over the same imported Noise transport type. It appends the candidate method and pending type inside the client module, where the original capability stores its channel privately. Four negative controls replace the remembered ID, bypass the receipt write, retain the request cap for the response, or omit the caller's ID from the sent record.

The production client and existing request methods are unchanged. A deployment choosing the experimental profile must route application traffic through the padded methods on both endpoints. This article establishes the client transition after a valid approval. Its remaining interfaces include delivery of the peer's response, server acknowledgment of that receipt, physical erasure and qualification of a release build.

Replay in the pinned verification environment with the lower graph's compiler exports.

```sh
python3 -B proof/padded-approved-session/check.py /graph/applications/exports
```
