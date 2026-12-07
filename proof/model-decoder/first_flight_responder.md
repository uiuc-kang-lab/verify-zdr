# The responder’s first Noise flight

For each selected ARM64 service, the checker starts at the successful offer-body write return, `0xb05a68`, with the retained stage-4 responder. It executes the call to `read_frame` on the accepted socket stored at worker SP+0x138. The worker supplies SP+0x3e0 as the body buffer, and 48 for both its capacity and protocol limit. The checker binds the same ELF’s Linux `recvfrom` syscall and errno classification at the header and body return PCs. It replays the socket and receive-loop obligations, then executes this call’s native result stores, saved-register restores and return. [Receive-loop proof](ACCEPTED-REQUEST.md) · [Worker and reader](first_flight_responder.py)

| Input on the local stream | Checked worker outcome |
| --- | --- |
| Zero or oversized big-endian length | Reports error 4 before a Noise read. |
| EOF or ordinary read error before completion | Reports error 3 before a Noise read. Interrupted transfers retry at the existing offset. |
| Complete body of 1 through 47 bytes | Dispatches the actual length to `Started::finish`, which rejects it, drops the handshake and reports error 4. |
| Complete 48-byte body | Enters the stage-4 Noise reader at `0xb06660` with the returned buffer and length. Its hash and DH calls receive the first 32 bytes in order. |

If the DH method returns None or an all-zero value, the reader returns None to its original caller and preserves the chaining state and transcript. For any nonzero returned shared secret, the reader passes the original chain key, shared secret and expand inputs to three HMAC calls. The native key setter stores the second expand output. At the Snow decrypt entry `0xb41eac`, the supplied nonce is zero, the 32 bytes of associated data are the returned mixed transcript hash, and the input is the final 16 bytes of that same frame. The output capacity is zero. Both halves of this check use the same physical worker stack offsets. [Reader obligations](first_flight_responder_tag.py) · [Per-image results](first_flight_responder-evidence.json)

The proof uses the original owned responder, separated valid live memory, ABI-conforming hash/DH/HMAC returns and ordinary local socket reads with valid thread-local state and no pending cancellation. A finite successful read supplies the next bytes of its stream under short reads and interruptions. Attributing that stream to a particular remote client requires ordered, byte-preserving delivery from the client. The nonzero-DH case ends at the entry to tag verification. [Offer transfer](../offer-wire/README.md) · [Responder provenance](RESPONDER-OWNER.md) · [Framed responder provenance](FRAMED-RESPONDER-OWNER.md)

Run from the repository with Capstone 5.0.6, triton-library 1.0.0rc4 and the Z3 executable recorded in the accepted-request evidence.

```sh
python proof/model-decoder/check_first_flight_responder.py ORIGINAL_ELF FRAMED_ELF --solver /path/to/z3 > /tmp/first-flight-responder.json
cmp /tmp/first-flight-responder.json proof/model-decoder/first_flight_responder-evidence.json
```
