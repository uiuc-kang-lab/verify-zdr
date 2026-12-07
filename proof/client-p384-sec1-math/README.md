# SEC 1 public-key decoding on P-384

For every input byte string, the mathematical decoder returns a pair of natural numbers `(x,y)` exactly when the input has one of the two SEC 1 wire forms below and `SOME(&x,&y)` belongs to HOL Light’s stock `p384_group`. On rejection its result is `NONE`. Every finite point with canonical coordinates round-trips through both encodings, and a fixed input can represent only one such point. [Wire relation and roundtrip](bytes.ml)

| Form | Meaning |
| --- | --- |
| 49 bytes, prefix 2 or 3 | The next 48 bytes are the big-endian X coordinate. Prefix 2 selects even Y and prefix 3 selects odd Y. |
| 97 bytes, prefix 4 | The first and second 48-byte fields after the prefix encode X and Y respectively, in unsigned big-endian order. |

Both coordinates must be below the field prime p. The proof obtains the curve equation from the stock group carrier and checks the selected binary’s named-curve record for NID 715. The equation is **y² ≡ x³ − 3x + b (mod p)**. A wrong tag or length, an infinity encoding, a noncanonical coordinate, an off-curve pair or a compressed X without a square root fails the relation. The total list function also rejects out-of-byte-range payload elements when a caller supplies natural numbers as a mathematical input. [Curve and canonical-coordinate proof](curve.ml) · [ELF binding](check.py)

## The compressed case

Let a be the canonical residue of x³ − 3x + b and let c = a^((p+1)/4) mod p. Since p is 3 modulo 4, Fermat’s theorem shows that if a has a square root then c² mod p equals a. For two canonical roots with the same square, the integral-domain square identity says they are equal or field negatives. For a nonzero root, the other representative p−c has the opposite parity.

`SEC1_SQRT_GUARD` proves that for every a and requested parity the test **c² mod p = a and (c ≠ 0 or even requested)** succeeds exactly when a canonical root of that parity exists. `SEC1_NATIVE_SELECTED_Y` relates the returned integer to the branch `c` on a parity match and `p−c` otherwise. This handles the zero-root edge directly. A separate theorem uses the stock NIST no-roots result to establish that the P-384 cubic actually has no finite point with Y=0. [Compressed-root and selector proofs](curve.ml)

`SEC1_DECODE_RELATION` uses the unsigned big-endian definition from the ECDSA numerical article. For uncompressed points, the implementation divides the 96-byte payload integer by 256⁴⁸ to recover X and takes the remainder for Y. The wire specification instead checks the concatenation identity X·256⁴⁸ + Y. A separate theorem shows that an actual pair of 48-byte fields gives exactly those two integers. The proof of `SEC1_ALL_FINITE_ROUNDTRIP` constructs both canonical byte encodings. [Byte proofs](bytes.ml) · [ECDSA public-point premise](../client-p384-equation/README.md)

## Relation to the original client

The checker pins the original client ELF, curve selection, both public-point widths at the signature adapter, and the ECDSA theorem that consumes a finite group member Q. The existing Rust `point_encoding` predicate checks form and coordinate bounds. A compressed quadratic nonresidue and a canonical off-curve uncompressed pair illustrate why a native curve check is also needed. [Source predicate](../../tee/boundary/src/p384_signature.rs) · [Verifier entry](../client-p384-verdict/README.md)

Applying the relation to a live `EC_POINT` requires the original parser and field operations to use the supplied slice, named group, correct big-endian integers, modular square root and parity branch. On numeric success the selected setter must store the same finite point with valid coordinate descriptors and Montgomery representation. Native allocation, scratch, field-helper effects, error propagation, and preservation of the point through key validation and attachment belong to that machine refinement. A native operational failure can interrupt a mathematically valid decode. The HOL article gives a numerical specification for checking those boundaries.

The public regression corpus contains the five keys from the archived AWS certificate path. For each, the checker compares the original uncompressed bytes with the original client’s recorded key digest, then checks the uncompressed, re-encoded compressed and opposite-parity forms with an independent library. The archived native run used uncompressed keys. Eleven rejection examples cover invalid framing, coordinate bounds, off-curve Y, and both prefixes of a nonsquare X. [Public checks](examples.py) · [Original certificate-path observations](../client-certificate-links/README.md)

## Replay

From the repository root with the pinned HOL Light and OCaml toolchain, a working Python `cryptography` installation, the original client ELF, and executable scratch space, run

```sh
python3 -B proof/client-p384-sec1-math/check.py "$PINNED_CLIENT_ELF" --hol "$HOLLIGHT_DIR" \
  > /tmp/p384-sec1-math.json
cmp /tmp/p384-sec1-math.json proof/client-p384-sec1-math/evidence.json
```

The default starts a fresh kernel. The optional `--hol-fifo`, `--hol-shared` and repeated `--hol-include` flags support the same ring checkpoint as the ECDSA equation proof. A fresh checkpoint child rechecks the complete stock Weierstrass, root-exclusion, group-computation and NIST P-384 sources before checking the local article. The verifier checks the pinned 2,201-file HOL source inventory, closed conclusions and kernel axioms. [Replay implementation](replay.py)
