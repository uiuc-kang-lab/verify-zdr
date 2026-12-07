# Signed test offers for both measured reference releases

The original and framed development EIFs have different services and different PCR0 and PCR2. This check forms a fresh ES384-signed COSE document for each profile and calls the offline verifier's ordinary `approval::verify` entry, which runs `client::approve`. The test supplies the profile's measured values, a public fixture challenge and a separate X25519 responder public key for each profile. A transient test CA certifies the ES384 signing leaf. The verifier's existing Rust test configuration supplies the CA and clock. The example's production command retains the embedded AWS root. [Rust test](../../tee/nitro/examples/verify-public-offer/tests/reference_releases.rs) · [Verifier](../../tee/nitro/examples/verify-public-offer/approval.rs)

The checker rehashes the supplied service ELFs, common client, packed model and checked-in tokenizer tables. It accepts the archived full-size reference report or a new run of the same fixture with matching artifact, EIF, PCR and bootstrap identities. That earlier exercise verified the signed sidecars against the actual EIF members. Its summary supplies the EIF identity and PCRs here. This test reads the model sequentially and performs no inference, EIF rebuild or guest boot. [Reference exercise](../../tee/release/exercise_reference_releases.py) · [Archived qualification](../../assurance/evidence/reference-release-profiles.json)

For each approved offer, the Rust test decodes the same document, checks the certified SEC1 leaf point against the independently generated test signer, and recovers the authenticated report data and PCR-derived measurement. Python feeds the exact offer bytes identified by the approval into the release collector's `measured_offer`. It checks those claims, all three signed PCRs, challenge, responder, service/model/tokenizer/configuration and the normal 675-byte policy encoding. The AWS root rejects both local documents at the certificate path. The original approval routine rejects a changed challenge, the opposite policy, and separate swaps of just the service identity or the PCRs. The release projection also rejects the opposite profile. [Cross-check](check.py) · [Stable output](evidence.json)

## Replay

From the repository root, use the pinned offline Rust environment and the same artifact paths as the full-size reference exercise. The tokenizer tables are read from the checkout. An optional `--qualification FILE` accepts the original full-size exercise's standalone report. The test creates fresh certificates and signatures on each run. Its checked output records the reproducible fields and SHA-256 digests of the checker, Rust tests, approval and release-projection sources, Cargo lockfile and embedded trust root. Source hashes are checked before and after the run. The parent qualification is matched by its measured artifact identities so a later exercise may use a new development signer.

```sh
source scripts/env.sh
python3 -B proof/measured-reference-offers/check.py --check \
  --original-service "$ORIGINAL_SERVICE" --framed-service "$FRAMED_SERVICE" \
  --trusted-client "$TRUSTED_CLIENT" --model "$MODEL"
```

These are host software tests with public fixture inputs. They supply no current AWS document, operator authorization, observed client–service session, production issuance rate or ownership witness for a running enclave. The test directly checks the successful approval and projection stages. An actual acquisition also requires the trusted observer, signed release validation, and fresh challenge on the selected service. [Live acquisition and replay](../../assurance/RELEASE-EVIDENCE.md)
