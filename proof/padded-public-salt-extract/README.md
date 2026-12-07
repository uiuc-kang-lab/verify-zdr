# The fixed public salt in the honest first Noise extraction

The selected channel names `Noise_NK_25519_ChaChaPoly_SHA256`. The protocol name is exactly 32 bytes. In the first honest handshake step it is the **HMAC key**; the **message** is the encoded honest X25519 shared point. The first extraction's output keys a two-call HMAC expansion, first on the byte 1 and then on the first 32-byte answer followed by the byte 2. The actual one-target first-flight tester presents the two public powers and expanded pair to its continuation. Its challenge interface makes no related-peer queries. [Selected suite](../../tee/src/channel.rs) · [Source correspondence](../padded-first-odh/first.rs) · [Direct-query theorem](../padded-direct-odh/direct.rs)

The new reduction compares three games using the same caller weights, honest exponent sampling, both public names and downstream tester.

1. The challenge point is the honest shared point. The tester encodes it, computes the fixed-public-salt HMAC and expands the result locally.
2. The challenger substitutes a point drawn independently from the declared finite reference distribution. Both public names still come from the original two draws. The tester performs exactly the same HMAC operations and runs the same continuation.
3. The challenger instead supplies an independent uniform 32-byte extraction key. The tester makes the same two HMAC expansion calls and runs the continuation.

The first gap is a single decisional DH challenge on this group, exponent law, reference distribution and encoding. Its tester performs one local extraction and two local expansion HMAC calls. The second gap asks whether fixed-salt HMAC on an independently sampled encoded reference point is computationally distinguishable from a uniform PRK through the specified expansion and continuation. The tester receiving the PRK performs two expansion HMACs. Both testers must also pay for the caller context and final vote. The first and third game counts are proved to be the original two endpoints of the DH-Extract term with exactly the reference population's additional multiplicity. The `fee` theorem substitutes their two gaps for the first-extract residual on each arm of the original one-worker fee. It retains both HMAC expansion terms, the conditional remaining handshake/traffic subtotal, and all original weights. The `worker_cap` corollary yields the exact primitive-price inequality consumed for an exposed worker by the feedback-aware application. The input masses and all computational estimates must use the same tester and denominator. [Reduction and fee](extract.rs) · [Original charge](../padded-odh-traffic/odh_traffic.rs)

To apply a standard group DDH estimate, its challenge distributions must match the selected exponent sampler and the reference law. The proof lets the caller choose that law explicitly. It supplies no equality between uniform subgroup exponents and the RFC 7748 clamped scalar distribution, and no uniformity assumption for the encoded Montgomery coordinate. The existing honest-row correspondence retains the actual exponent inputs and oriented traffic keys. [Sampling and sign quotient](../public-key-sampling/README.md) · [Native reached row](../padded-native-row-keys/README.md)

## Why an ordinary HMAC PRF bound does not finish the proof

The separation theorem changes an arbitrary keyed family only at the one selected public protocol salt. At that key it returns a fixed zero word for every message. Under a uniformly random secret 256-bit key, the original and modified oracle acceptance counts for **any** tester differ by at most one ticket in 2²⁵⁶. At the public protocol salt, a test for the fixed extraction word distinguishes this altered extraction from a uniform PRK with advantage **1 − 2⁻²⁵⁶** for every point. This calculation concerns the standard raw-PRK extraction game. It makes no attack claim about HMAC-SHA256 or about the restricted application's observation of expanded keys. It exhibits the extra assumption needed to justify a blanket public-salt extraction bound using ordinary secret-key PRF security. [Exceptional-key and public-key theorems](extract.rs)

Downstream, the two-send padded privacy theorem already reduces adaptive request/response encryption with independent traffic keys to full-block ChaCha20 PRF tests, including Poly1305 tags and the actual length headers. The split theorem replaces the final uniformly keyed Noise HKDF with two independent directional keys. Each direction uses one transport seal with nonce zero and empty associated data. The full padded response has 61,454 plaintext bytes, requiring 962 ChaCha20 block queries including counter zero. This local cryptographic budget does not supply a numerical attack-time advantage for the complete application tester, independent deployed entropy, or a native timing law. [Split and two-send comparison](../padded-split-traffic/README.md) · [Selected padded workload](../padded-packet-work/README.md)

## Reproduce

In the qualified Rust 1.100.0 and Verus environment, run

```sh
python3.11 -B proof/padded-public-salt-extract/check.py > /tmp/public-salt-extract.json
```

The checker verifies the registered boundary and cryptographic roster imports, then challenges HMAC argument order, exceptional-key behavior, independent-point extraction and the first arm's fee. [Checker](check.py) · [Verification receipt](evidence.json)
