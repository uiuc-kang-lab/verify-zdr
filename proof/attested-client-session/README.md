# A signed offer and the response released by one client session

`attested_client_session::authorize` returns a stdout capability only after the client has authenticated a Nitro offer, completed its Noise handshake, sent its request, opened a matching complete response and successfully flushed the ciphertext receipt. The bytes in that capability are exactly the response body after the ten-byte record header. Calling `into_body` returns the ordinary affine `stdout::CompleteBody`; its existing `write_to` theorem covers full output, interrupted or partial writes and final local stdout flush. [Session theorem](session.rs) · [Stdout writer](../../tee/boundary/src/stdout.rs)

The proof starts with the bytes of the standard 675-byte packaged policy. It uses the existing `unpack` proof to identify its PCRs, executable, model and tokenizer. It constructs the policy for the normal `effects::connect` path and retains the same approved `Established` value for the subsequent `effects::request`. Its single Noise session has the public key and report-data binding from the approved offer. The binding includes the exact challenge sent by the client and the policy deployment. The original signed COSE payload has the same binding. Its signed PCRs agree with the packaged PCRs or their distinct measurement preimages have equal hashes. The selected deployment’s configuration digest also equals the Noise digest of the limits in the actual offer. [Packaged policy](../packaged-offer/README.md) · [Production client](../../tee/nitro/src/protocol.rs)

The ordinary verifier calls `SystemTime::now()` during evidence verification, derives Unix seconds and can fail. A ghost field records that successful verification call’s own second. The signed timestamp is fresh and the original certificate path is valid under the exact embedded DER root at that second. The same certified public key verifies the original COSE signature. The article does not need an external observer’s time as input. Comparing clock results between a client and a separate offer-capture process requires an independent relation between their clocks. [Native authority](../../tee/nitro/src/verify.rs) · [Embedded root](../../tee/nitro/aws-root.der)

The returned capability carries an erased history. The outbound trace appends exactly the frames for this nonce, the first Noise flight, the encrypted request and the response receipt. Each completed frame has a successful local flush at the associated stream position. The inbound trace appends the original offer, second Noise flight and encrypted response. The request uses the ordinary CLI’s zero request ID and the supplied body. The receive state has the same approved session and transcript, retains that single sent request and has no prior receive. It opens the exact incoming ciphertext to a status-zero response with the same request ID. The receipt is the hash of that ciphertext. Success denotes the local stream flush; remote delivery remains an environmental fact. [Effects](../../tee/boundary/src/effects.rs) · [Record validation](../../tee/boundary/src/records.rs)

## Source boundary

The checker stages the unchanged executable protocol bodies for the production clock lookup, COSE and certificate checks, policy decision, Noise state transitions, frame writes and output gate. It strengthens contracts and records clock and flush observations in erased proof state. The ordinary CLI parses its policy with serde, reads the prompt after connecting, and sends its encoded application body. The portable theorem starts with the standard packaged policy and an already encoded body. The packaged-policy predecessor compared the normal native serde conversion with that profile. The checker pins the production CLI's exact call order, the network adapter's zero request ID, the authenticated prefix copy, status mapping and stdout body slice. The theorem projects that exact-sized response copy to a borrowed view of the same bytes. Native allocation, zeroization, operating-system behavior, real issuance, operator authorization and the SHA/ECDSA and Noise primitive contracts retain their own evidence requirements. The source theorem uses a single mutable stream handle across connect and request. The ordinary native caller constructs two short-lived checked adapters over the same stream.

The native probe compiles the original verifier, Noise initiator, single-operation stream adapter and receipt hash. Five finite runs stop at an invalid policy, the local challenge flush, an EOF, an incomplete length prefix or a zero-length frame. They check the exact emitted challenge bytes and absence of stdout authorization. These runs use policy and framing inputs only. A successful live release requires its own genuine session.

## Reproduce

From the repository root with the pinned tools and populated offline Cargo registry, run

```sh
source scripts/env.sh
python proof/attested-client-session/check.py > /tmp/attested-client-session.json
cmp /tmp/attested-client-session.json proof/attested-client-session/evidence.json
```

[Checker](check.py) · [Erased probes](vectors.rs) · [Evidence](evidence.json)
