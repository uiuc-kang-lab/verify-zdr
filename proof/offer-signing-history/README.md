# Signing history of an approved Nitro offer

For one approved offer, Verus follows each verification from the pinned AWS root through the intermediate certificates, the separate leaf, and the signed COSE document. The result keeps the receipt’s challenge, responder key, deployment binding, measurement comparison and verification second on the same witness. The admitted bundle requires between 2 and 17 signatures including the document. [Approval premise](../offer-qualification/offer.rs) · [Offer theorem](history.rs)

The parent signs the child's original DER `TBSCertificate`. A deterministic function of those bytes alone recovers the subject key used for the next signature verification. The proof rebases every required DER field into the signed span, including the lengths inside the subject public-key information and the offset past the bit string's unused-bits octet. The signed certificate inputs start with `0x30`. The signed COSE input starts with `0x84`. [Signed subject-key theorem](subject.rs) · [Production certificate parser](../../tee/boundary/src/attestation_der.rs)

## What the signing history implies

Choose a set of monitored signing keys, a function mapping wire encodings to signer identities, and a cut in the signing log. A check has a prior record when some entry before that cut names the same signer and the exact original message. This permits legal replay and alternative valid signatures on a previously signed message. For a concrete signature game, equivalent compressed and uncompressed encodings must map to the same mathematical key. [Numerical ES384 wire interface](../client-p384-encoded-equation/README.md)

If the pinned root's key is monitored, the proof gives one of these outcomes.

- All the checks have monitored signers and prior records for the original bytes.
- At the first unexplained check, a monitored key accepts an unrecorded message. Either that key has no prior record for its digest, or an earlier, different message under the same key has the same SHA-384 digest.
- A monitored signer previously signed this exact certificate, and its signed subject key falls outside the monitored set. The proof identifies that delegation even if the final report carries a valid signature from the unmonitored key.

All earlier checks in the latter two cases have monitored signers and matching prior records. The theorem `path_from_issuance` establishes the all-recorded conclusion when honest-key verification implies prior issuance and the issuer enrolled each subject to which it actually delegated along this path. It requires neither a unique signing event nor independent certificate checks. [Chain induction](history.rs) · [Earlier leaf signing game](../signed-report/README.md)

The verifier proves these statements for an arbitrary log and prefix. To infer genuine issuance in a deployment, the log must faithfully represent all signing activity up to the decision, with correct signer identities and provisioning. Mapping the native hash and signature decision to the games also retains the documented cryptographic and ordinary-execution assumptions. The archive contains a historical signature chain. A fresh device report for a selected release remains a separate requirement. [Native certificate handoffs](../client-certificate-links/README.md) · [Native hash interface](../client-sha384-rust-evp/README.md)

## Replay

Run from the repository root with the pinned Verus installation. The checker verifies the complete staged boundary and application articles with `--no-cheating` before checking mutations of the time cut, signing key, collision witness, delegation policy and signed inputs.

```sh
source scripts/env.sh
python3 -B proof/offer-signing-history/check.py > /tmp/offer-signing-history.json
cmp /tmp/offer-signing-history.json proof/offer-signing-history/evidence.json
```
