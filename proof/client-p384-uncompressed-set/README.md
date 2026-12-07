# The uncompressed P-384 affine setter

At the selected ARM64 client's uncompressed-octet call site, let `x` and `y` be the two normalized nonnegative field elements supplied to `EC_POINT_set_affine_coordinates`. For every `0 ≤ x,y < p`, successful allocation and field arithmetic give the following result.

- The setter writes canonical Montgomery representatives `xR mod p`, `yR mod p`, and `R mod p` to the destination's X, Y, and Z BIGNUMs, with `R = 2^384`. It sets `Z_is_one` to one. These coordinates decode to the finite affine point `(x,y)`, including when an individual affine coordinate is zero.
- The setter returns one exactly when `y² = x³ − 3x + b (mod p)`, the stock secp384r1 affine curve predicate. A curve mismatch returns zero after storing the coordinates. Its caller takes the success branch only on a positive result.

The instruction replay starts at `0x3d1118` with the incoming parser registers. It follows the call at `0x3d112c` to the affine setter at `0x3c73f4`, and checks the caller's result branch at `0x3d1130`. The two input BIGNUMs, context, destination and group are carried through that call. The input interface for the ordinary 97-byte encoding is `04 || BE48(x) || BE48(y)` after its two import and range checks. This article starts with their resulting arguments. [Instruction replay](setter.py) · [Evidence](evidence.json)

## Joining the physical field to the curve equation

The named-group setup runs again for the original secp384r1 group, its duplicate and the group actually attached to an ordinary key. For each group the checker reads the modulus and coefficients, follows the field Montgomery context at group offset 120, and checks that its embedded modulus equals the prime at offset 64. The physical tops of the prime, encoded coefficient a, encoded coefficient b and stored encoded one are 6, 6, 6 and 3 respectively, with sign zero. The replay calls the original `EC_POINT_new` in each group. The new point carries that same method and curve name, starts with a clear unit flag, and has three distinct cleared coordinate descriptors. This constructor replay uses the frozen successful allocation model. [Physical group and point join](physical.py) · [Montgomery context proof](../client-p384-mont-context/README.md)

The linked affine setter supplies the actual read-only `BN_value_one()` to the projective setter. The latter calls `BN_nnmod` separately on X, Y and ordinary one, always with the prime at group offset 64. The checker specializes the linked division proof to the field prime and verifies nine exhaustive classes over all unsigned 384-bit inputs. It checks the Euclidean remainder, normalized top, sign, destination and successful return. The five original output and scratch limb-pointer fields are unreadable until the first helper materializes their storage, covering an initially empty point. Subsequent capacity changes retain the live words under the arithmetic proof's allocation contract. [Native division specialization](reduction.py) · [Original division proof](../client-p384-remainder/README.md)

The two in-place encodings use group offset 120. After the actual `BN_is_one` succeeds on the ordinary Z, method slot 296 copies the group's encoded one from offset 128 into Z. The native infinity check then reads Z's physical top. The unit-Z curve test performs three field products and two additions. In order they compute `x²`, `x²+a`, `(x²+a)x`, `(x²+a)x+b`, and `y²`. The linked comparison receives the last two results in left/right order `y², (x²+a)x+b`. The normalized comparator proof covers either value of its constant-time flag. All thirteen possible signed comparator results are replayed through the setter and its caller. [Encoding](../client-p384-mont-encode/README.md) · [Product](../client-p384-mont-product/README.md) · [Short products](../client-p384-mont-short/README.md) · [Addition](../client-p384-field-add/README.md) · [Comparison](../client-p384/SCALARS.md)

The generated HOL Light predicate uses the operations and compared operands extracted from the linked code. The kernel proves equivalence to the stock affine Weierstrass predicate, the projection of unit-Z coordinates, the Montgomery addition and equality laws, and the specialization to the actual secp384r1 prime and coefficients. The prior field encoding and multiplication laws supply the remaining representation identities. [Curve article](oncurve.ml) · [Generated predicate](geometry.py) · [Field representation laws](../client-p384-point-blind/README.md)

## Replay and scope

From the repository root with the pinned HOL Light, Z3, Capstone, Triton, ARM64-capable Clang, LLD and QEMU installations, run

```sh
python -B proof/client-p384-uncompressed-set/check.py "$ELF" \
  --hol "$HOLDIR" --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" \
  --openssl "$OPENSSL_CRYPTO" --tmpdir "$TMPDIR" > "$TMPDIR/coordinate-set.json"
cmp "$TMPDIR/coordinate-set.json" proof/client-p384-uncompressed-set/evidence.json
```

`OPENSSL_CRYPTO` identifies `openssl/crypto` inside the locked `openssl-src-300.6.1+3.6.3` crate. By default the checker locates it in the repository's offline Cargo cache. The optional HOL checkpoint flags match the point-doubling checker. The native replay invokes the unmodified linked setter, checks top, sign, and every stored coordinate byte, then re-encodes the point. It uses ordinary public points, including archived certificate and COSE public keys, on QEMU max and cortex-a53. Six semantic controls alter only the checker's instruction map. [Public fixture](public.c) · [Replay oracle](public_replay.py)

The theorem assumes live compatible objects, admissible disjoint storage, valid frame and allocator behavior, and successful lower arithmetic. The division and field proofs use their documented representative nonwrapping layouts and leaf contracts, including capacity expansion and memory copy. The numerical statement covers the canonical pair supplied on the selected uncompressed branch. Allocation failures, intermediate arithmetic failures, other SEC 1 forms, byte parsing before the call, installation of this point into a key, deployed identity and certificate trust policy are separate obligations.
