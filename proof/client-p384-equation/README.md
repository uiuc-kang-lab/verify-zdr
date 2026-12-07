# The selected client's numerical ECDSA decision

Under the native representation and execution conditions below, the original ARM64 client advances past its ES384 test exactly when both input signature integers satisfy (1 ≤ r,s < n) and there is a **finite P-384 point** K satisfying both equations

```text
x(K) mod n = r
[s]K = [e]G + [r]Q
```

Here n is the secp384r1 group order, G is the standard generator, Q is the validated signer public point, and e is the unsigned big-endian integer represented by all 48 SHA-384 digest bytes. The adapter reads r and s in that order from the two 48-byte halves of the 96-byte signature. The equivalence covers every digest, including e ≥ n. [Theorem](equation.ml) · [Native signed-digit specialization](schedule.ml)

## Why the equations are equivalent

Let w be the inverse of s modulo n. The native callback computes u1 = e·w mod n and u2 = r·w mod n. The candidate [u1]G + [u2]Q equals [w]([e]G + [r]Q). Since the group has order n, multiplication by s and multiplication by w are inverse operations on every point in the group. Thus the candidate is the unique point solving the second equation. If that point is infinity, the affine getter fails. Otherwise the original comparison accepts exactly when its canonical X coordinate reduced modulo n equals r. This proof goes in both directions. [Group factorization and unique root](equation.ml)

The checker replays the **stock** HOL Light Weierstrass and NIST P-384 articles, including order primality, curve-group cardinality, abelianness and membership of G. `ECDSA_SELECTED_P384` specializes directly to `p384_group` and `G_384`. It proves the 384-bit bound for each of the three byte strings. It also reduces the two native signed-digit arrays to the standard exponents using the actual high-to-low loop, zero extension of the shorter row, and the Fermat inverse of s. The row for Q supplies u2 and the row for G supplies u1. The group properties therefore have stock mathematical proofs. Identifying the native key object with the supplied finite member Q requires the public-key conditions below. [Kernel replay](kernel.py) · [Scalar inverse](../client-p384-inverse/README.md) · [Signed-digit loop](../client-p384-point-mul/README.md)

The checker extracts the expression presented to the last `BN_ucmp` from the original ELF interpreter. It translates the operand tree, including the order of the two group powers, into a fresh HOL definition. The kernel proves `LINKED_CALLBACK_IS_EQUATION` and `LINKED_CALLBACK_P384_WITNESS` for that definition. The full cases cover out-of-range signature scalars returning zero, infinity causing the signed error return −1, a finite mismatch returning zero and a finite match returning one. At `0x3831ac`, status one advances to `0x3831b0`. The normal error and mismatch paths reject at `0x383440`. Negative status with failed Rust error allocation can instead reach the allocation-error handler. Subsequent deployment and report-binding decisions have their own checks. [Callback extraction](native_join.py) · [Rust verdict](../client-p384-verdict/README.md)

## Conditions for using the theorem at the native boundary

1. The chosen public key and its OpenSSL group represent the standard P-384 group, generator and field/order parameters. The point decoder and validation operations bind the received key bytes to the finite curve member Q passed to the theorem. The signature and digest borrows remain readable and stable. The digest must correspond to the intended signed bytes. The historical evidence below establishes this binding for the archived messages. [Order and digest width](../client-p384-order/README.md) · [Unsigned integer imports](../client-p384-import/README.md) · [Signed COSE input](../client-cose-signature/README.md)
2. BIGNUM descriptors, limbs, stack and context slots have the lifetimes, bounds, normalization, alignment, separation and allowed aliases required by their respective instructions. Capacity-scanning flagged objects have readable storage through their allocated capacity. Allocation, scratch expansion, runtime operations, destructors and the native ABI satisfy their stated memory contracts. Integer products, exponentiation, positive remainders and comparisons apply to those live representations with p for field arithmetic and n for scalar arithmetic. [Products](../client-p384-products/README.md) · [Wide remainders](../client-p384-wide-remainder/README.md) · [Scalar flags](../client-p384-scalar-flags/README.md)
3. On the arithmetic path, the recoder returns correctly represented digits and lengths for the two modular products. Group operations, including shortcuts, preserve the represented point and correct unit-Z hint for each permitted alias. The linked row, addition, doubling, batch affine conversion, and final X getter proofs establish the corresponding operations under their helper contracts. In particular numerical field results are canonical modulo p, and the finite X getter returns the canonical affine representative before reduction modulo n. These articles separately identify their remaining low-level storage, arithmetic and failure preconditions. [Recoder](../client-p384-wnaf/README.md) · [Addition](../client-p384-point-add/README.md) · [Doubling](../client-p384-point-double/README.md) · [Batch normalization](../client-p384-batch-affine/README.md) · [Affine X](../client-p384-affine/README.md)
4. Every reached coordinate blinding operation completes with an eventual nonzero in-range draw and **all six numerical field operations succeeding**. On this path scaling preserves the projective point. On six individually checked field failure paths the original blinder can return the preceding successful sampler status, even though it may have modified a coordinate. Its C return value alone cannot establish the condition for the ECDSA equivalence. No probability premise about the sampler is used. [Original blinding outcomes](../client-p384-point-blind/README.md)
5. Relevant operations on the ordinary numerical path complete, including return and cleanup. Propagated errors and aborts have their own classifications where checked. The equivalence supplies the numerical decision under these contracts. Whole-client approval, operational availability and signature unforgeability involve additional properties.

## Five published signatures

For each of the four certificate links, the checker reads the exact DER TBS bytes, the issuer's public point and the child's signature from the previously pinned AWS archive. For COSE it reconstructs the Sig_structure from the original public document and uses the leaf key. It recomputes SHA-384, compares the input and status hashes to the original client observations on two QEMU CPUs, and evaluates both displayed equations using independent affine modular arithmetic. The archive records the reconstructed public witness coordinates. A one-bit change to each digest fails the numerical test. The historical root certificate supplies the trust anchor and has no additional self-signature check in this path. [Historical checker](historical.py) · [Original native observations](../client-certificate-links/README.md)

The Rust caller also accepts a 49-byte compressed signer key. A separate execution check runs the original verification method with each of the five historical keys in both the 49-byte and the 97-byte SEC 1 encodings. On both QEMU CPU profiles, all five signatures passed with either encoding and a changed digest failed in each case. This exercises decoding on these five keys. General byte-to-point correctness remains a native proof obligation. [Native key-encoding checks](tests/key_encodings.py)

## Replay

With the original Linux ARM64 release ELF and the pinned OCaml/HOL toolchain, run from the repository root. The default starts a fresh stock kernel. Provide sufficient executable temporary storage.

```sh
source scripts/env.sh
python3 -B proof/client-p384-equation/check.py "$PINNED_CLIENT_ELF" --hol "$HOLLIGHT_DIR" \
  > /tmp/p384-equation.json
cmp /tmp/p384-equation.json proof/client-p384-equation/evidence.json
```

To repeat the native key-encoding checks, supply the AArch64-capable Clang, LLD and QEMU binaries used by the other native signature fixtures.

```sh
python3 -B proof/client-p384-equation/tests/key_encodings.py "$PINNED_CLIENT_ELF" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64"
```

For a resident kernel with the stock EC/misc prerequisites loaded, use `--hol-fifo`, `--hol-shared` and the same repeated `--hol-include` flags as the point arithmetic articles. That mode rebuilds all four stock elliptic-curve sources and the article in a fresh fork. Both modes check the 2,201-file HOL inventory and check the final axiom set. The portable receipt pins the proof sources, original image, parent reports and historical outputs. [Checker](check.py)
