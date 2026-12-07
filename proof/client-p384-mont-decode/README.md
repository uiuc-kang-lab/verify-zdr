# Native P-384 Montgomery decoding

For the selected ARM64 client and either P-384 modulus `M`, the native word reducer returns the six-word canonical value `T × R⁻¹ mod M` whenever `0 ≤ T < M × R`, where `R = 2^384`. Its input may occupy any physical top from zero through twelve, including leading zero limbs. This covers decoding the last order-inverse accumulator and reducing an ordinary product of two canonical operands inside the generic conversion path. [Checker](check_decode.py) · [Evidence](evidence.json)

The direct entry `bn_from_montgomery_word` takes the result BIGNUM in X0, a distinct writable scratch BIGNUM containing T in X1, and the current Montgomery context in X2. Its embedded modulus starts at offset 24, with top six at offset 32 and sign zero at offset 40. The word at offset 72 must be the negative inverse of the low modulus word modulo `2^64`. The input scratch has sign zero. The proof assumes valid disjoint objects and word arrays, nonwrapping addresses, ordinary ABI framing, and successful storage-preserving capacity expansions to twelve scratch words and six destination words. Arbitrary old padding is permitted. On success the return is one, the destination has top six and sign zero, and all twelve scratch words are cleared. The direct scratch and destination remain separate. The two public wrapper proofs include an input that is also the final destination.

## Checked arithmetic

The entry proof decodes the actual NEON load, signed lane comparisons, widening, masking and stores for all thirteen input tops. The two-word lane-index literal comes from the pinned ELF. Every live input word survives and each of the other words becomes zero, irrespective of its previous contents. The checker also verifies the early return on a failed scratch expansion. [Native paths](decode_paths.py) · [Instruction model](decode_machine.py)

Each of the six rounds reads the low word at its current physical window and passes its product with the context inverse, truncated to 64 bits, to the linked six-word `bn_mul_add_words`. The checker replays that helper's low/high multiplication proof, integer reconstruction and frame. It checks the result plus the incoming carry against the original seventh word. The linked instructions encode the carry through equality and unsigned comparison tests, including the case that the helper's returned word plus the old carry wraps to zero. Access outside the seven updated words would fail the row proof. [Word lemma](../client-p384-products/words.py) · [Round correspondence](decode_paths.py)

Write `B = 2^64`. At round `j`, the represented number is the twelve physical words plus the incoming carry times `B^(j+6)`. The native operation adds exactly `M × q_j × B^j` to that number, and the index-`j` limb becomes zero. After the sixth round the remaining candidate is `S + R × carry`, where S is the six-word upper half. Thus `R × candidate = T + M × Q` for `0 ≤ Q < R`. The checker establishes the actual six-word subtraction, its borrow bit, and the native vector/scalar selection and cleanup for both relative orderings of distinct input and output buffers. The bound `candidate < R+M` excludes a final carry of one paired with a borrow of zero. On the other three pairs the routine returns the candidate, subtracting M once when needed. [Integer proof](decode_math.py)

For all twelve-word inputs the returned integer is congruent to `T × R⁻¹` modulo M and lies in `[0,R)`. Under `T < M × R` the candidate is strictly below `2M`, yielding the canonical representative after the final subtraction. For each modulus, the wider input `T = M × (R+1)` fits in twelve words, produces `Q = R−1`, and returns M. Both the independent arithmetic oracle and original binary reproduce this limit.

## Caller and fixture coverage

The fixed-top and normalized wrappers reserve a temporary, copy the original BIGNUM into it, call this same word reducer and release the temporary. The latter also calls the verified top-normalization routine. The copy proof checks the actual source and byte count for both settings of the BIGNUM constant-time flag and arbitrary representable valid source/destination capacities. It imports successful storage expansion and ordinary byte-copy semantics. The wrappers check exact aliases, allocation/copy/reduction failures, returned status and context balance. A failed normalized wrapper still calls normalization on the existing destination during cleanup. The successful output enters normalization with top six. The in-place wrapper retains the same input through its scratch copy. [Caller proof](decode_paths.py)

The public QEMU fixture made 1,260 calls across 138 order cases and 114 field cases. It invokes direct reduction, the fixed-top wrapper with separate and coincident input/output, and the normalized wrapper with the same two layouts. It covers every physical top, high-word carries, the range boundary, spare capacity containing nonzero sentinels, and values derived from the original AWS certificate signatures and public keys. Each call must match an independent Python modular oracle, result top and sign. The raw call must also clear all twelve scratch words. The fixture loader preserves the selected client's original load segments. [C fixture](public.c) · [Oracle and public cases](decode_vectors.py)

```sh
PYTHONDONTWRITEBYTECODE=1 python3 proof/client-p384-mont-decode/check_decode.py \
  /path/to/nitro-client --clang /path/to/clang --lld /path/to/rust-lld \
  --qemu /path/to/qemu-aarch64 --tmpdir /dev/shm > /tmp/mont-decode.json
cmp /tmp/mont-decode.json proof/client-p384-mont-decode/evidence.json
```

Use the pinned ELF, Capstone, Z3, clang, LLD and QEMU from the preceding Montgomery multiplication proof. The caller must supply the documented modulus, low inverse, sign and range. The proof binds this operation at its software ABI. An operator-approved release and its device behavior require separate evidence.
