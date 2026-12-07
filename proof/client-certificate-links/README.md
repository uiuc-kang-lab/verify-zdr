# Certificate signatures from the Nitro trust root to the COSE signing leaf

For an accepted offer in the source verification theorem, every intermediate certificate and the separate signing leaf has a P-384 signature over its own DER `TBSCertificate` bytes, verified with its parent's encoded public key. The COSE signature uses that *same leaf's* public key and the original protected bytes and payload. The result covers a bundle of one through sixteen CA certificates, starting with the exact pinned root. Root trust comes from those pinned bytes. [Source theorem](links.rs) · [Offer witness](../client-cose-signature/message.rs)

## Native certificate link

The selected ARM64 client's `verify_link` at `0x389618` receives the parent and child DER slices and the profiles parsed from them. The checker follows its original linked instructions through return. With valid profile spans inside the service's admitted document size, it checks the issuer/subject comparison and the optional authority/subject key identifiers. When these comparisons pass, the native SHA-384 helper receives the child's original TBS start pointer and exact length. The signature helper receives the parent's point contents after the unused-bits byte, its 49- or 97-byte width, all 48 octets returned by SHA-384, and the child's original 96-byte scalar pair from its parsed profile. A failed hash, either invalid scalar or a false signature result returns false. [Native instruction checks](machine.py)

Two native loops implement byte equality. For an arbitrary position with a positive remaining count, separate instruction rules check both byte read addresses and values, cursor advancement, remaining count, the immediate mismatch exit and the final matching iteration. The Verus induction identifies this lifetime-bounded loop with equality of the supplied slices. The complete caller applies the two loop rules across 38 path classes and checks the return address, stack pointer and callee-saved general-purpose registers. Z3 and Bitwuzla check both loops and each caller path. [Comparison and chain induction](links.rs) · [Per-path results](evidence.json)

The native theorem starts from two valid parsed profile records, stable memory and the usual ABI and slice preconditions. Successful hash and P-384 operations have the helper contracts recorded for the selected client. The proof covers the parent's actually returned hash bytes even when those bytes are arbitrary. The native parser's construction of every profile, the complete certificate-loop implementation on all encodings, cryptographic unforgeability and truthful live issuance remain separate obligations.

## Original AWS replay

A read-only debugger observes the archive runner in two ARM CPU configurations over a private local socket. For each of four certificate links it compares the bytes at the native calls with the parent's DER public key, the child's TBS bytes, an independent SHA-384 digest and the child's SEC1 scalar conversion. It observes each positive verifier return, the final leaf slice and the COSE check. The root in the binary matches the first bundled certificate. The historical reference instant is 1680004560. This fixture passes the certificate and signature checks and fails the application's service claims. [Native observer](observe.py) · [AWS fixture provenance](../../tee/nitro/tests/fixtures/aws-attestation/provenance.json)

Replay with the Triton installation and native tools used for the [signed message](../client-cose-signature/README.md), from the repository root.

```sh
source scripts/env.sh
python3 proof/client-certificate-links/check_links.py /path/to/nitro-client \
  --clang /path/to/clang --lld /path/to/ld.lld --qemu /path/to/qemu-aarch64 > /tmp/client-certificates.json
cmp /tmp/client-certificates.json proof/client-certificate-links/evidence.json
```
