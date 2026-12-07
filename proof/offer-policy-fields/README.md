# Release policy strings in a qualified offer

A successful call to `offer_policy_fields::verify_fields` binds the three PCR strings and three deployment digest strings to the same attestation document, verification second, challenge and responder key as the public-offer receipt. The manifest must have version 1 and model size 1,192,099,840 bytes. Each PCR must contain a nonzero byte. The three deployment digests occupy the executable, model and tokenizer positions in that order. [Verified functions](fields.rs) · [Underlying same-call proof](../offer-qualification/README.md)

## Field conversion

`decode(hash, fields)` accepts exactly when `valid(fields)` holds. Each PCR has 96 ASCII hexadecimal characters. Each deployment digest string has 64. Characters may be digits, lowercase a–f or uppercase A–F. Each pair gives the high nibble followed by the low nibble of the output byte. `signed_hex(text, bytes)` describes that relation, `byte_at(text, i)` gives byte i, and `unique_hex` proves that one spelling has at most one decoding. This is the alphabet used by the signed release checks. [Normal configuration](../../tee/nitro/src/config.rs) · [Release PCR selection](../../tee/release/gate.py)

The checked output contains each PCR, the measurement, the four deployment fields and their aggregate digest. The measurement preimage contains the NUL-terminated measurement domain followed by PCR0, PCR1 and PCR2. The configuration preimage contains the NUL-terminated policy domain and Noise pattern, followed by the unsigned big-endian request and response bounds `00 00 40 08 00 00 f0 00`. Its SHA-256 fills the fourth deployment field. The deployment digest hashes the NUL-terminated deployment domain followed by all four 32-byte fields. The proof uses the actual production preimage constructors. [Preimage implementation](../../tee/boundary/src/preimage.rs) · [Measurement implementation](../../tee/boundary/src/attestation_acceptance.rs)

`verify_fields` passes the locally produced PCRs and deployment to the existing approval function. Success gives the decoded strings' exact wire offsets, the archived clock and challenge, the raw offer and policy digests, and the signed-document witness. As in the underlying theorem, the document's PCRs either agree with the decoded policy or give different preimages with the same measurement hash. The receipt uses the selected observation time. Trust in the external clock and operator remains an issuance premise. The boundary and Noise hash interfaces are generic. Acceptance equates their configuration digest on this exact call. Evaluating both implementations as SHA-256 on other preimages uses the native primitive contracts.

The checker extracts the selected field order, manifest checks and PCR guard from the native configuration. It lowers the iterator's all-zero comparison to the verified nonzero scan, and the radix conversion to a nibble loop on the signed-policy alphabet. Its host executable compiles the original `serde` types, `config::hex`, `ClientPolicy::policy`, `Manifest::identity`, SHA primitives and deployment methods against the staged boundary. All 484 possible pairs of signed-domain ASCII characters are compared with the original radix parser. Policy-only vectors check lower- and uppercase spellings, JSON whitespace, byte order, a final nonzero PCR byte, an all-zero executable digest, three independently zeroed PCRs, all six field widths, version and both neighbors of the selected model size. No attestation input is needed for these conversion checks. [Native vectors](vectors.rs)

The callable interface takes deserialized fields and raw policy bytes separately. Relating a particular signed JSON document to its fields requires a byte-level parser or re-encoding proof in its caller. The receipt also relies on the selected SHA, signature and attestation primitive contracts and on independent authentication of the operator's release.

## Reproduce

From the repository root with the pinned Verus installation and populated offline Cargo registry, run

```sh
source scripts/env.sh
python proof/offer-policy-fields/check.py > /tmp/offer-policy-fields.json
cmp /tmp/offer-policy-fields.json proof/offer-policy-fields/evidence.json
```

The checker verifies the entire staged boundary with `--no-cheating`, applies semantic mutation controls, and runs the native policy comparisons with `cargo build --locked --offline --release`. The receipt pins the predecessor, staged sources, inputs and verifier tools. [Checker](check.py) · [Recorded evidence](evidence.json)
