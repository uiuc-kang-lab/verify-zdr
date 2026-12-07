# Ownership of an approved receipt at signing time

A successful client call supplies the nonce, approval, verifier time, exact certificate and COSE signature inputs, and the corresponding Boolean results. The source proof recovers the parsed claims and the certificate path used by this same call. Given an ordered execution with the embedded root already enrolled, the Verus theorem `owner_from_approval` establishes at least one of the following outcomes.

- One epoch at the decision has the approved challenge, responder key, deployment fields and measurement. Its responder key occurs only once.
- The binding or deployment hash collides on two different inputs from this execution.
- Another recorded epoch reused the owning epoch’s responder key.
- The registry records a prior signature on the exact report input, but no matching signature before verification has a note tied to an epoch already present when that signature was issued.
- A genuinely signed certificate delegates to a subject whose key was outside the monitored enrollment at its next check.
- The run-wide signing game records an accepted verification under an enrolled signer without a prior signature on that input.

Each row contains epoch starts since the preceding event, the registry operation and an optional signing note. Starts in a row precede its operation. A valid note binds the mathematical signer identity and the exact signed bytes. The signed payload must parse to the epoch’s actual measurement and report binding. Duplicate signatures are allowed. One corroborated matching signature before verification suffices.

The theorem applies to the decision prefix as well as the supplied whole run. A later epoch cannot justify an earlier signing. The `later_epoch` lemma gives a three-operation trace with an enrolled signer, a recorded signature and a later epoch start. Its registry missing-input flag stays clear and the signing still lacks a prior epoch. `stable_signing_evidence` proves the result of this check survives any extension after verification.

## Replay and deployment scope

From the repository root, source `scripts/env.sh` and run `python3 proof/receipt-owner-signing/check.py`. The checker replays the staged client and registry with strict Verus, then checks six semantic mutations covering the evidence time, signed input, missing alternatives and decision cut.

Use on a deployment requires a faithful ordered record of epoch starts, signing events and verifications. It also requires an accurate mapping from accepted certificate key encodings to the signers used in the cryptographic game, including equivalent encodings of the same public key. The theorem identifies what must be measured and bounded. The frequency of each exception, the issuer’s production behavior, the concrete verifier’s primitive conformance and the release authorization remain separate obligations.
