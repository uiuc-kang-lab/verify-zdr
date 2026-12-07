# Checked Nitro certificate path and evidence acceptance

Production `NitroVerifier` invokes `attestation_acceptance::verify`. The executable
code in `attestation_der.rs`, `attestation_path.rs` and `attestation_acceptance.rs`
is checked by Verus. There is no native whole-chain validation contract or
native X509 decoder on this path. The native adapter supplies individual SHA256,
SHA384 and raw-point P384/ECDSA operations, trusted clock/root selection and final
output copies. Their implementation correspondence remains a named obligation.

## Certificate language and path policy

The certificate policy is deliberately restricted to this Nitro profile:

| Structure | Checked rule |
| --- | --- |
| Framing | At most 1,024 bytes per certificate; fully consumed Certificate/TBS layout; minimal definite lengths for inspected TLVs; version 3 with extensions and no unique-ID fields. |
| Algorithms | Inner and outer signature AlgorithmIdentifier bytes agree and select ECDSA/SHA384 without parameters. SPKI selects EC/P384 with the exact supported OIDs and compressed or uncompressed point length/tag. Native arithmetic rejects infinity and off-curve points. |
| Serial and signatures | Positive minimally encoded serial of at most 20 significant bytes, plus a required sign-padding zero when applicable. Canonical positive ECDSA DER integers are converted to exact 48-byte `r` and `s`; the native signature primitive checks their mathematical validity. |
| Time | UTC or GeneralizedTime with seconds and `Z`; valid Gregorian dates from 1970 through 9999, with GeneralizedTime restricted to 2050 onward. Every certificate is valid at the supplied client time, inclusive of both endpoints. |
| Names | Nonempty issuer/subject SEQUENCE spans; child issuer equals parent subject byte for byte. Their internal attribute syntax is opaque. This is a restricted equality rule, not general RFC5280 name normalization. |
| Extensions | Unique supported OIDs only: basic constraints, key usage, subject key identifier, authority key identifier and CRL distribution points. Unknown extensions, including unsupported constraints, are rejected even when noncritical. |
| Constraints | Basic constraints must be present and critical. Every CA has `cA=true` and certificate-signing key usage; the signing leaf has `cA=false` and digital-signature usage with neither certificate-signing nor CRL-signing usage. Key usage must be present. |
| Path length | Each CA permits the number of remaining intermediate CAs. Counting all intermediates is at least as strict as exempting self-issued intermediates. |
| Key identifiers | SKI/AKI are optional and noncritical, with the supported 20-byte key-identifier encoding. A present child AKI requires an equal parent SKI. Their absence does not replace any signature or issuer check. |
| Trust and order | One to sixteen CA certificates, exact compiled root first, then ordered intermediates; the separate signing leaf follows. There is no alternate-path search or system-root fallback. |
| Signed bytes | Every non-root certificate signature is checked under its parent's key over the original complete TBS TLV, including its header. Trust in the root comes from exact pinned bytes, not its self-signature. |

Noncritical CRL distribution points are retained as opaque data and ignored.
There is no CRL/OCSP validation. The profile does not claim full ASN1 or RFC5280
conformance, every possible AWS certificate format, or current hardware acceptance.

`path::verify` returns a private `LeafKey` only with a `certified` witness linking
that exact point to the pinned root, every accepted certificate profile, supplied
time, name/identifier link and signature input. Hash and signature predicates
are individual primitive contracts; they are not an assumption that the whole
path is valid.

## Composed acceptance

`attestation_acceptance::verify` combines the checked envelope and signed-document
decoders, freshness arithmetic, restricted path, COSE signing-byte encoder and
signature primitive. Success constructs a private `Accepted` value. One
`authenticated` witness identifies all of:

- The original evidence's exact protected-header, payload and signature spans.
- The parsed required fields, PCRs, report data and valid timestamp window.
- The exact pinned root, ordered certificate bundle and certified leaf point.
- The signature over `Signature1` with the original protected/payload bytes.
- The domain-separated SHA256 measurement of PCR 0/1/2 and exact signed report data.

Its policy view fixes platform `aws-nitro-enclaves-v1`, non-debug, no
application-only enclave claim and `AwsManaged` TCB status. This is an acceptance
result, not deployment authorization: the client must compare its approved
measurement, deployment and challenge/key binding, then complete Noise.

The top-level theorem proves successful acceptance satisfies this profile. It
does not claim every valid general X509 chain is accepted, or construct a
computational reduction for certificate signature forgery. The DER framing and
selected primitive byte checks have stronger local round-trip/completeness
contracts; do not infer completeness for the entire path from those lemmas.

## Reproduction and remaining premises

```sh
source scripts/env.sh
python3 tee/boundary/check-attestation-acceptance-proofs.py
cargo test --manifest-path tee/Cargo.toml -p confined-nitro --lib verify::tests --locked --offline
```

The semantic regressions require actual failed proof obligations; syntax errors,
solver exhaustion and process failures do not count as rejected mutations.
The release gate includes the full boundary proof and these regressions.

Signed local fixtures exercise the real native cryptographic primitives. A
pinned [historical AWS sample](../nitro/tests/fixtures/aws-attestation/provenance.json)
also supplies a genuine root/intermediate/leaf chain and COSE signature. Its
application fields differ from this service, so it is not accepted as a current
service session and cannot substitute for Nitro deployment acceptance.

Remaining premises include primitive implementation/security, root provenance,
AWS signing authority and truthful evidence, client clock/policy, native wrapper
copies/effects, allocation and compiler/runtime preservation. No universal
physical erasure or full-service computational confidentiality theorem follows
from this acceptance proof.
