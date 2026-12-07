# Caller-buffered padded Noise operations

The experimental `send` and `open` functions invoke the existing checked `Channel::seal_once` and `Channel::open_once` for requests and responses. Both accept a direction and a public body cap from 1 through 61,440. A response operation also takes the retained eight-byte request ID. Request operations accept the existing validated request envelope, including its original ID. Response operations require the matching ID and an existing canonical status and body.

Supply plaintext scratch of exactly `cap + 13` bytes for a request and `cap + 14` bytes for a response. The complete wire frame is twenty bytes longer than scratch, accounting for the four-byte public header and sixteen-byte authentication tag. Opening also takes caller release storage of at least `scratch length − 4`. A caller can allocate all three buffers using public data before receiving any private record.

Sending writes the canonical padded envelope directly into scratch, seals it at nonce zero and sets the checked big-endian ciphertext-length header on success. On a successful open, the proof identifies the returned record with the canonical plaintext authenticated under the channel's receive key. Conversely, every valid, matching record in a canonical plaintext actually appended to the channel's receive log is recovered byte-for-byte. A successfully authenticated malformed envelope can consume the receive operation and still produce no application record. The exact call-count postconditions distinguish public input and capacity failures from attempted transport operations. An attempted operation preserves the session, endpoint, transcript and opposite traffic log.

Every normal return leaves the entire caller plaintext scratch zero. Failed sends clear the entire wire buffer. Failed opens clear the entire release buffer. Successful opens clear the unused suffix and retain the validated original record in the release buffer. The implementation allocates no intermediate plaintext vectors. These are program-level byte postconditions of the verified clear operation. Compiler-level erasure, storage after private delivery, production negotiation and a deployment build of these operations require separate qualification.

The checker pins the padded codec and qualified boundary compiler exports and compiles the actual operations with Verus. Four controls remove the tag from the send header, substitute another response ID, retain decrypted scratch or accept nonzero fill. Replay in the pinned verifier environment with the lower graph's exports.

```sh
python3 -B proof/padded-channel-operations/check.py /graph/applications/exports
```
