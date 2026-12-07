# The public offer's recorded verification time

When the public-offer helper approves a decoded release policy and wire offer, one signed COSE document backs the returned key, limits and challenge at the **recorded verification second**. The previous production approval contract exposed an authenticated document at an existentially quantified time. The stronger contract retains the evidence from the particular verifier instance used by the call. [Public-offer helper](../../tee/nitro/examples/verify-public-offer/approval.rs) · [Source theorem](offer.rs)

The witness identifies the original evidence suffix of the offer, the protected header and payload signed by the leaf key, the parsed claims, certificate path and signed timestamp. The signed report data binds the receipt's challenge, responder key and all four deployment digests. The original offer contains the receipt's exact request and response limits. The timestamp admits an age of at most 300,000 ms and a future offset of at most 30,000 ms against that same Unix second. The verifier checks the certificate validity intervals at that second as well.

The non-test helper uses the single 533-byte DER trust anchor built into the selected native verifier. The accepted path has that exact root at cabundle index zero. The signed PCR0, PCR1 and PCR2 agree with the selected policy measurements, or their different domain-separated preimages have the same SHA-256 digest. Likewise, if an independently authenticated policy file has the receipt's policy digest, either its bytes are the actual policy input or the two byte strings are a SHA-256 collision. [Compiled trust anchor](../../tee/nitro/aws-root.der) · [Normal certificate path rule](../../tee/boundary/src/attestation_path.rs)

## Where the proof attaches

The checker stages unchanged executable bodies of the production client, Nitro verifier, parser and certificate validator. It strengthens the contracts of `verify_evidence`, `verify_claims` and `client::approve` to retain the actual verifier instance and its permitted clock result. The clock wrapper runs the same `Some(self.instant)` expression as the helper. The normal helper's input bounds, offer decode, application-limit checks, approval call and success-receipt assignments are extracted and checked in Verus. The proof represents hex fields by their bytes and `Result` rejection by `None`. The first-flight buffer stays local to the ordinary helper and its normal caller retains zeroization.

The proof starts with the release policy's parsed deployment hashes and three PCRs. JSON decoding, the native SHA/ECDSA primitive implementations, receipt text serialization and the operator's signature-verification and selection process remain premises when using this result on an external archive. The checker pins the normal configuration and receipt code and compiles the unmodified native helper alongside the verified projection. The time argument comes from the observer. Establishing that observer's clock, fresh physical issuance, the selected hardware and a completed application handshake requires separate evidence.

## Archive replay

The only attestation bytes in the runtime fixture are the unmodified public AWS historical sample. Its original certificate path and COSE signature pass under the compiled root at Unix second `1680004560`. The normal service acceptance path rejects this sample at `Document`, because it does not contain the required application profile. Its signed millisecond timestamp falls within the verifier's freshness window at integer seconds `1680004531` through `1680004860`, inclusive. The checker also exercises the unchanged certificate path at a later, expired second. No release-specific successful offer or fresh deployment is supplied by this archive. [AWS sample provenance](../../tee/nitro/tests/fixtures/aws-attestation/provenance.json)

From the repository root, with the pinned Verus toolchain and populated offline Cargo registry, run

```sh
source scripts/env.sh
python proof/offer-qualification/check.py > /tmp/offer-qualification.json
cmp /tmp/offer-qualification.json proof/offer-qualification/evidence.json
```
