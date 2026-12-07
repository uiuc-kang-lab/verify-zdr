# Public packet context bootstrap

The checked entry points run the selected length-dummy game's public setup sequence on the existing executable query driver and a sealed packet port. In fresh mode they submit Start, Context and Prologue. In next-context mode they keep the same driver, queue and port and submit Context and Prologue under the existing Start. Both modes enroll the context and record the public feedback that makes its role channels available. The scheduler determines whether each operation is permitted.

## From an actual context response to the offer

1. The adapter checks the source request and response limits, the configuration digest in the deployment, and the challenge length. The supplied challenge is used even when a previous context received the same bytes. The erased `Challenges` history records the input for a separate freshness premise.
2. The Context reply must be present and contain exactly 32 bytes. The adapter takes those actual bytes as the public key for that enrolled context. For the selected process, the remaining representation obligation identifies those bytes with its returned group element.
3. The adapter hashes the repository's deployment and binding preimages. Its issuer receives a claim containing the context number, exact challenge and key, deployment fields, limits and resulting binding. Authorization can fail. Issuance takes the permit that authorization returned for this claim. The provider trace records the claim even on denial, missing evidence or malformed evidence. The deployment supplies the authorization relation, digest correspondence and valid evidence. For a Nitro instantiation this requires evidence that the authorized responder owns that key and the authentic provider can issue the bound attestation.
4. The source offer encoder writes the key, four deployment fields, limits and evidence into the canonical ZTO1 offer. Evidence length is 1 through 16,384 bytes. The selected Prologue call carries the binding digest, raw challenge and that encoded offer at the same context address. Ready requires the returned pair to flatten to the source's framed challenge followed by its framed offer and requires recorded Output feedback.

## Public transcript and continuation

`Journal::begin` snapshots the existing driver, queue and port. `PublicHistory` retains executable commands, scheduler outcomes, typed forwarded arguments and the actual public replies, including malformed and silent returns. `Journal::linked` relates that transcript to every scheduler transition and every port transition, to its prior-plus-new invocation log, and to the actual queue. The projection of Forward actions equals the charged calls. A consumer can receive the public history while borrowing the same sealed port for subsequent protocol work.

`handoff_from` gives the exact per-channel charges and residual word stack, including stopped runs. Enrollment and feedback consume zero hidden words, and every forwarded call consumes one, including a silent call. Each completed fresh context spends three and each subsequent context spends two. The implementation reserves enough private words for its maximum possible number of calls. Every terminal outcome has a public explanation. An early halt after issuance keeps the actual offer and context key available for examination.

The [typed packet adapter](typed_setup_reply.md) implements the Ready-pair representation on this bootstrap. From an actual returned pair it constructs the public bytes, and the inverse recovers both frames in order. Concrete group-key and hash-key representations still need to match the selected challenger.

## Replay and scope

The checker verifies the exact public setup channels and process order of the pinned CryptoVerif game, the source binding/offer encoders, and the upper setup article with strict Verus. The native fixtures cover refusal, missing and malformed replies, wrong configuration and limits, authorization denial, absent/empty/oversize evidence, maximum-size evidence, truncation, swapped frames and trailing bytes. Two contexts use one sealed port, two distinct returned keys, the same challenge and only one Start. SHA-256 and an independent byte-for-byte reconstruction check the successful source offer and binding.

From the repository root, source `scripts/env.sh` and run `python3 proof/ideal-attestation/check_public_context_bootstrap.py`. The local executable fixtures use `sha256sum`. Their native adapters exercise the published Rust interface. The strict theorem is generic in the declared hash/provider and port contracts.

The process returns a public hash-key value on Start, a public group element on Context and two distinct framed outputs on Ready. Here the Start result is an opaque present byte string, the group element uses the agreed 32-byte public encoding and the Ready pair is flattened by concatenation. Applying the theorem to a release requires those encodings, the real challenger and signing distributions, and the deployment’s ownership and authorization evidence. Fresh randomness and collision probabilities belong to the chosen source law.
