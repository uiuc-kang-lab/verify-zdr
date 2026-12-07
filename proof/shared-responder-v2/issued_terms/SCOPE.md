# Original issued responder terms

For one addressed, unused external responder on a common successful issued epoch, the byte interpretation of the original CryptoVerif process yields the same responder point, authentication tag, ordered receive and send keys, and framed second flight as the measured Noise state machine. The proof uses a mathematical pairing of the two responder scalar draws. The simulator obtains its ordinary issued return through the existing interface. All five lemmas are erased at compilation.

## What the check covers

The original pre-transformation game has SHA-256 `f56409a051cd3c340b21a9a8367d1ea10be415017368141ce264af87538be513`. The checker regenerates it from the repository, authenticates the issued-game, membership and external-responder receipts, checks declarations and macro positions, then parses the setup and both responder helper definitions and the responder role through its first reply. It checks the failure continuations, ordering of the one-use gate, index and comparison in the earlier-flight search, variable bindings, constructor patterns, and both output branches. It lowers expression trees from the original source into pure Verus specifications. Unsupported syntax at one of these sites fails the check.

The five strict proofs establish the 32-byte zero test, the complete interpreted calculation with failure and protected branches, its specialization to an issued split, the faithful typed external return on the same issued epoch, and the selected application's use of the actual final journal row. The last proof uses the earlier offer entry, its challenge, the measured source record, and the normalized history before that final row. It provides the exact `anonymous_responder_link::compare` matching condition and calls the existing `keys` lemma on the private material actually released to that row.

The earlier-flight comparison uses the prior successful normalized InitiatorFirst outputs in the same game context. That publication can precede an attempted client socket write. The tagged first input still enters responder authentication in full. The correspondence theorem starts at a successful enrollment. A refused setup produces no such responder activation. An already spent responder or failed process1/prepare2 returns no tuple in the interpreted calculation.

## Assumptions still required

- A byte interpretation selects X25519 group encoding, the protocol-name initial hash, a fixed SHA-256 interpretation of the public hash choice, HMAC/HKDF with ordered outputs, ChaCha20-Poly1305 with its nonce convention, typed status encoding, framing and deployment-field serialization. The interpreter maps a rejected DH to the zero branch and represents the zero element by 32 zero bytes. The general failure equivalence requires canonical encoding for an all-zero DH return. A successful issued split already forces both DH values to be nonzero, so the selected-run theorem introduces no DH-width premise. Mapping arbitrary peer inputs to CryptoVerif group elements, including noncanonical X25519 encodings, and instantiating the earlier-flight cofactor class remain separate obligations.
- The selected group encoding must represent the first point consistently in the abstract group, point-to-string casts, the measured DH and the transcript hash. The fixed instantiation of the hash choice ignores the sampled hash-family key. Concrete security of that choice, deployment SHA-256, AEAD, and HKDF, as well as the collision, PRF and other probability terms of the CryptoVerif theorem, remain external to the term calculation.
- The typed raw port must deliver the addressed game's four fields, including private status, on exactly the consumed row. The proof's `faithful` predicate connects those fields to the independently evaluated game result. An execution-level realization still has to establish that transport law, successful issue, correct public history and spent state, and coupling of the actual private static and ephemeral draws. Equality for fixed paired draws alone supplies no probability law for sampling, rejection, concurrency, scheduling or adaptive stopping.
- The comparison uses the verified upper application's selected profile, authenticated offer and shared challenge. Evidence for that release profile and an authorized platform run are separate. Whole-program simulation, application leakage and an end-to-end numerical release bound remain open.

The existing exponent proof counts all 32 seed preimages of each clamped exponent. The entropy-fill proofs identify which service and client bytes supply a successful draw on their respective schedules. The remaining distributional step binds those draws to the actual reached game activations, with failures, interleaving and stopping. [Exponent law](../../noise-packets/packet_exponent_law.md) · [Service entropy](../../entropy-sampling/README.md) · [Client entropy](../../client-entropy/SAMPLING.md)

The group interpretation preserves the received public-key bytes in the transcript and reduces the point inside the group operations. Both selected service ELFs pass the original first 32 bytes to hashing and DH. Existing mathematics covers noncanonical encodings, twist inputs and zero. Applying it to the selected history still requires connecting the actual projection's decoding, field operations, swaps and output encoding to that invocation. [Public class](../../public-key-sampling/PUBLIC-CLASS.md) · [Provider proof](../../public-key-sampling/PROVIDER-LADDER.md) · [Selected ARM64 first flight](../../model-decoder/first_flight_responder.md)

## Replay

From the repository root with the pinned verification tools, run

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/issued_terms/check_issued_terms.py > /tmp/issued-terms.json
cmp /tmp/issued-terms.json proof/shared-responder-v2/issued_terms/evidence.json
```

The default rebuilds the joined anonymous-responder proof from its authenticated sources. It checks the 18 dependency lists, source hashes and counts, including the existing tokenizer specification shim. It then verifies the five new lemmas with `--no-cheating` and exercises the six controls. Use `--work NEW_DIRECTORY` to retain the generated terms, logs and imported hashes. [Joined responder receipt](../anonymous-responder-link-evidence.json) · [Term checker](check_issued_terms.py)

The recorded replay used `--exports` with the 36 metadata files from the completed 2,186-check predecessor build. This mode authenticates the same sources and copies the pinned metadata to a fresh import directory. A separate replay changed `application_frame.vir` and confirmed that the checker rejected it before verification. A fresh build can produce different metadata because the compiler records paths. [Qualified metadata](qualified-exports.json) · [Replay evidence](evidence.json)

Four controls change the key order, first DH peer, framed packet order or enrollment challenge in a copy of the generated game. Each fails its intended proof. Two more change the one-use guard or the same-context history search and fail the structural checks.
