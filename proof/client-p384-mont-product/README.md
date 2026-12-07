# Six-word P-384 Montgomery multiplication in the selected ARM64 client

For either P-384 modulus `M`, the selected six-word `bn_mul_mont` returns one and writes exactly `A × D × R⁻¹ mod M` into its six output words, where `R = 2^384` and `0 ≤ A,D < M`. This covers separate inputs and output, either input as output, a separate square output, and an in-place square. The magnitude may have leading zero words. `bn_mul_mont_fixed_top` takes this route when the modulus and both physical operand tops are six and output expansion succeeds. With nonnegative inputs it sets result top six and sign zero. `BN_mod_mul_montgomery` then normalizes this same result. [Checker](check_mont_product.py) · [Receipt](evidence.json)

The input arrays each provide six little-endian unsigned 64-bit words, with stable modulus and low inverse storage. The low constant satisfies `M[0] × n0 ≡ −1 (mod 2^64)`. It is `0x6ed46089e88fdc45` for the order and `0x100000001` for the field. The argument count is six. The modeled buffers occupy valid aligned, nonwrapping storage, with a private stack frame and one of the five exact alias layouts above. At the BIGNUM boundary the proof uses the ordinary ABI and a successful capacity operation that preserves existing operand words, including an aliased input. It checks that failed capacity expansion returns zero before the fixed-top routine calls the arithmetic kernel. The receipt binds the original executable, decoder, solver, runner tools and all inherited source pins. [Call and storage proof](mont_wrapper.py)

## Native recurrence

The checker decodes the selected ELF and follows the scalar count-six branch at `0x3a8ce0`. For each of six multiplier digits it records the actual operand addresses and multiplies, updates the six stack words, and retains the additional high word. It checks pointer/counter progression and stack/register preservation at the cuts. Only the scalar path enters the theorem. The return restores the original stack pointer and callee-saved registers, and clears the six scratch words. [ARM state and code traversal](mont_trace.py)

Let `B = 2^64`, `d_j` be the actual next multiplier word and `T_0 = 0`. At each step the native low multiply gives `q_j = ((T_j + A × d_j) × n0) mod B`. Its canceled low word and carry follow from the checked inverse congruence. With the unsigned low/high halves paired at their actual uses, Z3 checks the exact integer equation

```
B × T_(j+1) = T_j + A × d_j + M × q_j
```

The rows hold for arbitrary unsigned word products in their exact range. The checked low/high product identity and radix expansion substitute the actual factors, including correlated limbs in a square. The separate induction gives `0 ≤ T_j < 2M`, which permits one high bit and a single final subtraction. The six-row sum gives `R × T_6 = A × D + M × Σ q_j B^j`. The final native subtract propagates borrow through the seventh word and each conditional select recovers the correct six-word result. The checker then uses the modulus-specific Bézout identity to derive the unique canonical Montgomery residue. This is an instruction-model and SMT proof with explicit arithmetic cuts. [Integer obligations](mont_algebra.py) · [Shared word-product identity](../client-p384-products/binding.py)

## Calling boundaries

The frozen order inversion schedule records 486 calls to this six-word kernel and all four alias kinds it uses are covered here. Its retained context must supply the indicated order and low inverse. The affine general-Z path calls `BN_mod_mul_montgomery` at `0x3d3754` with stored X and an ordinary squared inverse. The field result applies there if both operand tops are six. The branch classifier checks all 48 other physical top pairs in `0..6`; each reaches the separate generic multiplication/squaring and reduction path. [Order schedule](../client-p384-inverse-window/README.md) · [Affine extraction](../client-p384-affine/README.md)

The forward conversion adapters pass the context's leading embedded `RR` BIGNUM as the second operand. When the stored number is `R² mod M`, this product represents `A × R mod M`. Its physical top and the input's physical top govern fast-path eligibility independently. The order's canonical `RR` has six words and the field's canonical `RR` has five. A positive ordinary signature scalar can have one through six words. The raw multiplication itself never needs `RR`. Both reverse conversion functions call the distinct `bn_from_montgomery_word` routine. A universal proof of that reduction, the generic short-width paths and the numerical contents produced by successful context setup are separate obligations. The native fixture directly checks forward conversion and decoding of its public cases.

## Replay and controls

The fixture exercises 221 public order cases and 232 public field cases, including values from the six signatures and public keys in the archived AWS document. For each case both the raw kernel and the ordinary wrapper must return the independently computed product. The driver then checks forward conversion and an in-place decode against Python integers. Among the 453 cases, 96 ordinary reductions retained a nonzero seventh word before the final subtraction. The public input/output digests are listed in the receipt. The existing fixture loader preserves all original ELF load segments. The SMT controls challenge an omitted high product, a lost seventh limb and reversed final selections. Arithmetic controls check a changed low inverse and an unscaled product. [Public driver](public.c) · [Independent corpus and oracle](mont_vectors.py)

```sh
PYTHONDONTWRITEBYTECODE=1 python3 proof/client-p384-mont-product/check_mont_product.py \
  /path/to/nitro-client --clang /path/to/clang --lld /path/to/rust-lld \
  --qemu /path/to/qemu-aarch64 --tmpdir /dev/shm > /tmp/mont-product.json
cmp /tmp/mont-product.json proof/client-p384-mont-product/evidence.json
```

Use the pinned Capstone library and Z3 executable from the scalar-product proof environment. The result concerns arithmetic in the identified software image. Device enrollment and authorization require separate release evidence.
