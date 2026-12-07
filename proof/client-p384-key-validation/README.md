# Public-key validation in the selected ARM64 ES384 verifier

On the selected client’s successful point-decoder continuation at `0x38f618`, let the source point represent a canonical finite secp384r1 pair `(x,y)`. Its ordinary nonnegative BIGNUM coordinates have normalized live magnitudes `xR mod p`, `yR mod p`, `R mod p`, where `R = 2^384`, and its unit-Z flag is one. Under the storage, allocation and arithmetic contracts below, the actual `EC_KEY_check_key` at `0x3c51f8` returns one. The ECDSA callback reads the same key’s independently copied public point at `0x3cb98c`, with the original live coordinate words, curve ID and flag. [Evidence](evidence.json) · [Copied-key route](../client-p384-key-copy/README.md)

## What the linked client checks

The checker replays the original copied-key path with the instructions of `ossl_ec_key_public_check_quick` at `0x3c5294` in place of its former successful-call premise. In one symbolic memory it follows the installed key, its copied group and its copied point through four calls testing infinity, the prime-field dispatch and the getter for both ordinary affine coordinates. The getter decodes Z, X and Y through the selected group’s Montgomery context. The caller tests each ordinary sign and compares each output to the field prime from the same group. It releases the nested getter and range context frames before the curve test reuses the released slots. [Joined execution](join.py)

On that point the native field calls compute `x²`, `x²+a`, `(x²+a)x`, `(x²+a)x+b` and `y²` in the field representation. Their actual destinations, operand order and final comparison match the previously checked unit-Z predicate. The group cofactor has top one, sign zero and word one in the selected named, duplicated and key-attached group constructions. The ordinary public key’s private component is null. These branches establish the success return without a subgroup scalar multiplication or a private-key check. [Curve predicate](../client-p384-uncompressed-set/README.md) · [Cofactor construction](cofactor.py)

Both Bitwuzla and Z3 check the joined 894-instruction caller path. All 33 native instruction stores during validation address the caller’s stack. Summarized calls have separately specified scratch writes. The HOL Light article proves the three coordinate decodings give `1,x,y` and both coordinates lie below `p`. For every finite pair satisfying the SEC 1 curve equation it also proves the point is distinct from the identity, has exact order `n_384` and is sent to the identity by multiplication by `n_384` in the stock NIST group. [Numerical theorems](validation.ml) · [SEC 1 relation](../client-p384-sec1-math/README.md)

## Scope and replay

The input representation relates the machine magnitudes to the mathematical pair. The numerical Montgomery and comparator theorems justify materializing the corresponding normalized values at the linked arithmetic call boundaries. Eligible sources, relocatable disjoint objects, valid stack, ordinary OpenSSL flags and method tables, live group parameters and successful allocation, context, arithmetic and later signature-construction calls use the documented predecessor contracts. The symbolic caller composes a copied group with the selected physical field parameters. The separate construction replay checks those parameters’ ordinary named-group instances. This result covers the positive key-validation step. Byte decoding before this continuation, the numerical signature decision after the callback and release trust are separate claims. [Montgomery decoding](../client-p384-mont-decode/README.md) · [Field context](../client-p384-mont-context/README.md)

The erased ARM64 fixture checks 12 distinct public points in compressed and uncompressed form on both QEMU `max` and `cortex-a53`. It requires all 48 calls to validate and checks unchanged coordinate descriptors, backing pointers and complete stored values, plus both decoded affine values and their normalized widths. The four semantic controls run only against the checker's instruction map. [Fixture](public.c) · [Inputs and expected outputs](public_replay.py)

Use the pinned client ELF, HOL Light tree, native tools and Python dependencies specified in the predecessor receipts. `OPENSSL_CRYPTO` is the `openssl/crypto` directory in `openssl-src-300.6.1+3.6.3`. The checker locates the locked source in the repository Cargo cache if that option is omitted. From the repository root run

```sh
python3 -B proof/client-p384-key-validation/check.py "$ELF" \
  --hol "$HOLDIR" --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" \
  --openssl "$OPENSSL_CRYPTO" --tmpdir "$TMPDIR" > "$TMPDIR/key-validation.json"
cmp "$TMPDIR/key-validation.json" proof/client-p384-key-validation/evidence.json
```

`--part machine`, `--part mathematics` and `--part metadata` reproduce their respective parts of the same JSON independently. The optional HOL FIFO and include arguments follow the SEC 1 checker. The default fresh-kernel invocation loads `EC/nistp384.ml` from the pinned source tree.
