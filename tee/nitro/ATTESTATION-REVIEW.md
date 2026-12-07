# Nitro attestation boundary review

Production `src/verify.rs` calls the checked
[certificate and acceptance path](../boundary/ATTESTATION-ACCEPTANCE.md), which
composes the [COSE envelope](../boundary/ATTESTATION-PARSER.md) and
[signed-document/signing-byte](../boundary/ATTESTATION-DOCUMENT.md) proofs.
Only individual hash/P384/ECDSA operations, trusted root/time selection and
output copies remain in the native verifier. No native X509 parser or generic
OpenSSL path builder runs on the production acceptance path.

This is an internal review record and a set of executable/formal regressions,
not an independent audit or a proof of OpenSSL, AWS or Nitro hardware. The
[trust inventory](../../assurance/tcb.json) records the remaining premises.

## Evidence and authorization

| Check | Enforced behavior |
| --- | --- |
| Envelope | Nonempty, at most 16 KiB, fully consumed four-field COSE_Sign1, untagged or tag 18, definite containers/strings. Non-minimal definite CBOR argument widths are accepted. |
| COSE algorithm | Exact protected ES384 header, empty unprotected map, 96-byte signature; no algorithm fallback. |
| Payload | Definite map with required typed fields and no unknown/duplicate fields; unique PCR indices in 0–31, at most 16 CA certificates, each 1–1,024 bytes. Original certificate/payload spans are borrowed. |
| Freshness | Trusted client time; evidence at most 300 seconds old or 30 seconds in the future. Invalid arithmetic or pre-epoch client time fails closed. |
| PCRs and binding | SHA384 PCR 0/1/2, each 48 bytes and not all zero; exactly 32 signed `user_data` bytes; `nonce` and `public_key` absent or null. |
| Certificates | Checked restricted P384/SHA384 profile, exact compiled root first, ordered intermediates, exact issuer/subject bytes, validity, constraints, path lengths, key usage and optional key-identifier matching. Unknown extensions fail closed. |
| Signed bytes | Every non-root certificate signature covers its original TBS TLV; the COSE signature covers `Signature1`, original protected header and payload, and empty external AAD. |
| Returned profile | Fixed Nitro platform and AWS-managed TCB classification; domain-separated SHA256 of PCR 0/1/2 and the exact signed report data. |

The certificate contract specifies the intentional restrictions in detail. In
particular, exact Name equality is not general name normalization; noncritical
CRL distribution points are opaque and no revocation is checked. Native
cryptographic allocation/FFI behavior is not bounded by the parser's logical
collection bounds.

The returned measurement is not approval. `ClientStart::accept` compares the
operator-approved measurement, deployment and locally computed binding of
protocol, fresh challenge and server public key. Noise binds the same value in
its prologue, and must complete before application plaintext is released.
The deployment includes executable, model, tokenizer and service configuration.
These checks depend on authentic policy distribution, challenge entropy,
cryptographic security and faithful native wrappers.

Noise NK authenticates the server, not an approved client identity. Any client
that completes a fresh session can submit a request. A fresh challenge limits
cross-session replay; the timestamp window is not a persistent replay cache.

The checked P-384 signature adapter decodes both 48-byte big-endian components
of the 96-byte certificate or COSE signature. It calls the native primitive
only when both integers are in the range from one through the subgroup order
minus one. OpenSSL receives those same two slices in order, the selected public
point and the SHA-384 digest. The verified certificate profile checks SEC 1
compressed keys with either parity tag and uncompressed keys. Each encoded
coordinate must lie in the P-384 base field, including zero and excluding the
field prime. Compressed-point recovery, curve membership and the ECDSA group
equation remain native obligations.

## Findings addressed

- The former native X509 parser could accept a valid certificate prefix with
  trailing junk. Exact checked Certificate framing now requires complete input
  consumption; no native re-encoding comparison is needed in production.
- Missing/inappropriate signing usage and weak or wrong-curve certificates
  fail the explicit checked profile. Signature algorithms are fixed to SHA384
  with P384 keys throughout the accepted hierarchy.
- Byte-array/text confusion, duplicate fields, positional document arrays and
  unbounded container growth are rejected by the checked signed-document parser.
- The historical AWS sample contains missing AKI/SKI extensions that OpenSSL's
  `X509_STRICT` rejects. The replacement path permits their absence, while a
  present child AKI must match the parent SKI. Root, issuer, time, constraints,
  path length and every required signature remain checked. Strict mode was not
  simply disabled on the former general-purpose path builder.

These changes narrow and specify the accepted language. They are not evidence
that AWS-signed documents could previously be forged.

## Reproduce the evidence

```sh
source scripts/env.sh
python3 tee/boundary/check-attestation-acceptance-proofs.py
cargo test --manifest-path tee/Cargo.toml -p confined-nitro --lib verify::tests --locked --offline
```

Local private-root fixtures use real signatures to exercise production
verification; production cannot inject their root. Tests cover malformed
signed data, wrong roots/signatures, date and path/profile failures, parser
representation boundaries, key usage and algorithm restrictions. The proof
regressions mutate actual checked decisions and require failed proof obligations.
Exact test/proof counts belong to the generated logs for that source snapshot.

The [historical AWS fixture](tests/fixtures/aws-attestation/provenance.json) pins
its repository commit, hash, timestamp and MIT-0 license. Its chain and COSE
signature can be checked at its historical timestamp. Its application fields are
not this protocol, so it does not satisfy this service's complete acceptance
policy and is not current Nitro deployment evidence.

## Remaining obligations

AWS signing-key custody, truthful PCR/NSM statements, hardware isolation, guest
kernel/bootstrap, trusted client clock and policy remain assumptions. PCR 0/1/2
do not enforce parent-instance or IAM-role restrictions. Client root/image
withdrawal and updates remain operational obligations; short evidence age is
not revocation checking.

The Linux ARM64 candidate has machine proofs for SHA-384 initialization, the
final length trailer, the native capability branch and 48-byte digest output.
Its linked SHA-384 provider table selects the proven initialization and final
wrapper paths and the exact updater that maintains the 128-bit bit count.
The complete update and compression routines, EVP routing, point decoding,
curve arithmetic and ECDSA verification remain implementation premises.
[Native SHA-384 proof](../../proof/client-sha384/README.md)

CBOR serialization and X509 fixture construction are
used only for development tests in the verifier. The separate NSM driver still
has its own codec/device boundary. Native wrapper copies/effects, Rust/LLVM and
runtime preservation also need proof.

Current NSM evidence, approved image measurements, launch and teardown still
require Nitro acceptance. Any profile compatibility change must be explicit and
re-proved. This component does not establish physical erasure, whole-service
computational secrecy, side-channel resistance, availability or model quality.

## References

- [AWS root-of-trust verification](https://docs.aws.amazon.com/enclaves/latest/user/verify-root.html)
- [AWS cryptographic attestation](https://docs.aws.amazon.com/enclaves/latest/user/set-up-attestation.html)
- [Pinned AWS sample provenance](tests/fixtures/aws-attestation/provenance.json)
