# Responder ownership from a monitored client approval

On a successful call, the numeric position of each certificate or report check in the issuer history follows from the completed verification stream. The caller supplies no list of positions. The source wrapper invokes `client::approve_monitored` once, using the concrete P-384 `Keys` implementation and the same oracle, nonce, input offer and verification clock. It returns the original accepted Noise handshake. The ownership result applies to its approval. The reusable theorem `issuer_owner` also accepts the approval and monitored port postconditions from a session caller. [Source wrapper](approval.rs) · [Ownership theorem](owner.rs)

## Which history is compared

Take an annotated issuer snapshot through the actual approval decision. Its ordered sequence of completed verifications must equal the port’s completed verification sequence, including the history that preceded this call. Equality checks the normalized signer, original message, submitted signature and actual Boolean. The snapshot may contain additional enrollment or signing rows between verifications. The root that signed the first certificate must have an enrollment before that check. A mere timestamp or a matching last signature is insufficient to identify this snapshot.

The theorem counts completed verifications before the port’s transaction anchor. For source query `j`, it selects that count plus `j` among the issuer snapshot’s verification occurrences. The resulting positions are in range, strictly increasing, and distinct for byte-identical repetitions. They are joined to the same occurrences in the actual raw oracle history.

The monitoring interface normalizes public keys, so an issuer may retain a different SEC 1 encoding of the same mathematical key. An intermediate proof replaces only this call’s verification records with the original raw checks from its source log at the derived positions. It proves exact equality of the observable traces, preserves every epoch start and signing note, and leaves enrollment and signing events intact. The existing approval theorem runs on those source-exact rows. A second proof transfers its result to the original issuer snapshot, including the epochs available when each prior signing happened. The decision-prefix result holds independently of any later rows. [Canonical keys](../signing-key-identity/README.md) · [Completed occurrences](../monitored-signing-callback/README.md) · [Approval and issuance](../receipt-owner-signing/README.md)

## What the result says

The original decision snapshot contains a unique responder epoch matching the accepted nonce, responder key, deployment and measurement, or it contains one of the following events.

- The accepted and issued binding inputs expose a digest collision.
- Another responder epoch reused the accepted responder key.
- A prior signing of the exact report input under the accepted signer lacks a report-provisioning note that was valid at its own signing time.
- A verified delegation encounters an unenrolled child key after an accounted chain prefix.
- A successful verification under an enrolled signer lacks a prior signing of that original message in the snapshot.

Establishing authentic enrollment and signing records, authentic epoch annotations, the decision boundary and the complete ordered verification stream is an external requirement. Concurrent verifiers sharing an issuer can use this statement when their completed events are faithfully associated with the chosen port. The normalized-history conclusion uses the full mathematical registry even if the executable monitor has exhausted storage. A runtime no-verdict supplies no clean-registry certificate. Using an operative port’s loss flag for this issuer snapshot additionally requires its enrollment and signing observations to agree in order, as well as its verifications. The application also retains the selected verifier’s cryptographic, time and hardware premises.

## Replay

```sh
source scripts/env.sh
python3 -B proof/monitored-session-owner/check.py --check
```

The checker pins the monitored source, concrete key identity and issuance proofs, verifies the complete single crate with one worker, and compares the wrapper’s executable tokens to its one expected call and unchanged return. Five targeted mutations exercise occurrence offsets, raw-check selection, verification-stream equality, preservation of issuer notes, and the missing-input event. The symbolic regression has three identical verifications, one before the anchor, with enrollment and signing between the later occurrences. It uses no generated attestation. This article adds no native fresh-approval execution.
