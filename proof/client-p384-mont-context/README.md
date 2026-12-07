# Montgomery contexts in the selected ARM64 P-384 group

The checker follows the pinned client's ordinary `EC_GROUP_new_by_curve_name(715)`, `EC_GROUP_dup` and `EC_KEY_set_group` calls. At each of the three groups, offset 120 points to the field Montgomery context and 144 to the order context. For each modulus `M`, the BIGNUM at context offset 24 holds the unsigned six-word modulus. Offset 0 holds unsigned `2^768 mod M`, with physical top six. The field remainder has five significant words and a zero high word. The order remainder has six significant words. The two correction words at offsets 72 and 80 are `-M^-1 mod 2^64` and zero. The radix width at offset 88 is 384. Each duplicate owns distinct context, remainder and modulus storage.

The same execution checks the encoded curve coefficients at group offsets 96 and 104, the minus-three flag at 112, the encoded field one at 128 and the empty precomputation at offsets 152 and 160. The public generator check consumes the selected generator's actual encoded coordinates, and its linked implementation returns successfully. The arithmetic observations are available under `contexts` and `group_fields` in [the receipt](evidence.json).

## How the values arise

The instruction walk follows the linked word inverse, the division of `2^64 * inverse - 1` by the low modulus word, and the second, in-place division of the 13-word integer `2^768` by the complete modulus. It observes each actual input and result before checking the final padding and deep copies. Two existing machine-code results discharge the exact `bn_div_words` leaf for divisor `2^64−1` and the ordinary six-word `bn_mul_mont` leaf on matched aligned operands. All other reached arithmetic, including field encoding, normalized remainder correction, point membership, group dispatch and storage copies, runs through the selected instruction stream. Integer solver queries independently check uniqueness of each normalized remainder and of its correction word.

The checker follows one successful allocator layout, with newly returned aligned blocks at increasing addresses, initialized bytes for zero allocation, an explicit stack, and the usual memory copy, move, set and release effects. It executes the linked `BN_CTX` allocator, pool and nested frame code. Two consecutive setups per modulus share a pool and are required to reuse objects with retained limb capacity. Registers, flags and unrelated vector lanes are unconstrained at each public entry. Summarized calls havoc all caller-saved register contents, including the high halves of V8–V15. Native returns preserve X19–X29, SP and the low halves of V8–V15. Each data access must fall within declared storage, the initialized read-only image, or a file-backed GNU_RELRO range. The checker rejects reads from mutable executable globals. It identifies the selected static ELF and assumes the recorded post-load RELRO values and ordinary successful external storage semantics.

For the symbolic-register instruction walk, `EC_KEY_set_group` starts on a fresh, zeroed key with its selected ordinary method. The independent fixture instead calls the actual `EC_KEY_new`, then attaches the group and compares both contexts, coefficients and precomputation state across all three genuine groups on QEMU max and cortex-a53. The fixture runs using the original client load segments. This evidence covers the fixed public parameters and successful paths. It leaves allocation failure, arbitrary heap placements, mutable process initialization, other providers, side channels and the general elliptic-curve point formulas beyond the stated results.

## Replay

Use the same selected client, Triton, Capstone, Z3, clang, lld and QEMU as the parent receipts. Put Triton and Capstone on `PYTHONPATH`, then run from the repository root.

```sh
python proof/client-p384-mont-context/check_context.py "$ELF" \
  --solver "$Z3" --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" \
  --tmpdir /dev/shm > /dev/shm/mont-context.json
cmp /dev/shm/mont-context.json proof/client-p384-mont-context/evidence.json
```

Five semantic controls change individual instructions in the checker’s private instruction map and must fail at their intended arithmetic or copying observation. The native fixture always uses the original binary.
