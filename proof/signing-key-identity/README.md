# P-384 signing-key identity

`Keys` implements the online signing adapter’s `Normalizer` for every source byte string. The registry identity of a valid finite P-384 point is its 49-byte compressed SEC 1 encoding. Both admitted wire encodings of the same point yield exactly the same bytes. Distinct valid points have distinct identities, and each incorrect input has its own identity disjoint from every valid point. [Normalizer](signing_key_identity.rs) · [Field arithmetic](field.rs) · [Receipt](evidence.json)

| Input | Identifier |
| --- | --- |
| 49 bytes, prefix 02 or 03, canonical X | Original bytes. When X has no corresponding point, this compressed input has a singleton identity and verification rejects it under the stated verifier contract. |
| 97 bytes, prefix 04, canonical X and Y satisfying the curve equation | Prefix `02 + (Y mod 2)` followed by the original 48-byte X field. |
| Every other byte string | Byte FF followed by the entire original input. This includes out-of-range coordinates, canonical-format off-curve uncompressed pairs, hybrid tags, infinity and truncated inputs. |

The function calls the original certificate-profile `p384_signature::canonical_point` before inspecting X or Y. For uncompressed keys it then checks the curve equation with executable field arithmetic over 48-byte big-endian values. Verus proves the carry and borrow recurrence, modular addition, multiplication over each of the 384 multiplier bits, and equality with the stock parameters in `y² ≡ x³ − 3x + b (mod p)`. Only a successful range and equation check can discard the uncompressed Y bytes. For example, replacing Y in a valid public point with an off-curve value of the same parity produces FF followed by the entire substituted key. [Original point filter](../../tee/boundary/src/p384_signature.rs) · [Native input bounds](../client-p384-canonical-point/README.md)

For two inputs denoting finite points, the Verus theorem `keys_agree` characterizes equal output as equal X and equal Y parity. HOL Light proves this criterion is equivalent to equality of both coordinates in the stock P-384 group. It also checks the prefix recurrence, the compressed and uncompressed wire interpretations, decode of the canonical bytes and injectivity. The invalid case uses the exact decoder result for tag FF. `SIGNING_KEY_DECODE_PRESERVED` and `SIGNING_KEY_OBSERVER` show that any observer of the decoded key has the same result for the two byte representations. The numerical ES384 status reads the key only through `sec1_decode` before applying the callback to the digest and signature. The raw status also checks the signature length and splits its two 48-byte scalars. [HOL article](identity.ml) · [Stock SEC 1 proofs](../client-p384-sec1-math/README.md) · [Encoded ES384 status](../client-p384-encoded-equation/README.md)

## Application boundary

`source_verdict` covers the original source-admissible domain of the online adapter. At a fixed digest and scalar-valid signature, successful valid encodings must give the verdict for their mathematical point. A backend must also reject invalid source-admissible keys and the tagged bytes it receives for an invalid uncompressed key. The theorem then identifies the verdict before and after normalization, including rejection. On the immutable archived sample the independent OpenSSL decoder agrees on all five public keys. For a deployed verifier, this composition still requires the actual point-decoding, curve validation, mathematical signature computation and ordinary completion conditions of the selected native client. The actual answer returned by an external oracle must agree on each reached query. These statements concern identity and the verdict; they give no deployment probability or execution-time estimate. [Original point decoder](../client-p384-point-octets/README.md) · [Compressed setter](../client-p384-compressed-set/README.md) · [Uncompressed setter](../client-p384-uncompressed-set/README.md)

For a crate with the original `p384_signature`, `attestation_parser`, and `online_signing_adapter` modules, copy `field.rs` beside `signing_key_identity.rs` and register the latter as `pub mod signing_key_identity`. Use `signing_key_identity::Keys` where the adapter expects a `Normalizer`. The standalone checker stages the exact original point filter, big-endian source specification and trait declaration. When the online adapter is present it checks its current trait text too. The checked Rust uses ordinary slice and Vec operations and assumes successful output allocation.

## Replay

Use the repository’s pinned Verus and HOL Light tools plus Python with the cryptography package. The default checks the stock curve and new theorems in a fresh HOL kernel. A prepared ring checkpoint can use the same optional `--hol-fifo`, `--hol-shared`, and repeated `--hol-include` arguments as the SEC 1 parent. A writable executable scratch filesystem is needed for compilation. [Checker](check.py)

```sh
python3 -B proof/signing-key-identity/check.py --verus "$ZDR_VERUS" \
  --hol "$HOLLIGHT_DIR" --tmpdir "$TMPDIR" --check
```

The executable fixture calls the verified trait method on 56 inputs and compares its actual bytes with the independent SEC 1 oracle. These include both representations and both parities for the archived points, five same-X/same-parity off-curve substitutions, both encodings of the unliftable X=1, range boundaries, and nested FF tags. [Executable fixture](fixture.rs) · [Independent oracle](vectors.py)
