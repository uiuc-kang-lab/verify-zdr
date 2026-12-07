# Native 48-byte P-384 big-endian import

The selected ARM64 client’s `BN_bin2bn` returns the unsigned big-endian value of all 48 input bytes. If the first nonzero byte is at offset `k`, the result has exactly `ceil((48-k)/8)` significant 64-bit limbs, with its least significant limb first, a nonzero highest limb and sign zero. The all-zero input yields `top == 0`. That fast return preserves the destination’s old sign. Fresh descriptors and the ECDSA callback’s cleared scratch descriptor start with sign zero, so their zero result also has sign zero. [Native checker](check.py) · [Scalar callback proof](../client-p384/SCALARS.md)

The two signature halves reach the Rust `BigNum::from_slice` wrapper from `0x38f6a4` and `0x38f6e4`. For a 96-byte signature, the native `components` function supplies its first and second 48-byte slices. The checker follows the successful adapter branches and checks preservation of both slice operands across intervening calls. The wrapper calls `BN_bin2bn` with the slice pointer, length 48 and a null destination at `0x3910e0`. The resulting pointers go to `ECDSA_SIG_set0` in r, s order. The native setup conditions include successful point/key and signature-object construction. [Production signature adapter](../../tee/nitro/src/verify.rs) · [Component contract](../../tee/boundary/src/p384_signature.rs)

The ECDSA callback calls the same routine at `0x3cbbf0` with the original 48-byte digest and its third `BN_CTX_get` slot. The previous symbolic callback proof checks the digest length, operands, successful result and subsequent modular products. This checker replays that call schedule. It separately follows all branches of the linked `BN_CTX_get` to confirm that each non-null return passes through `BN_zero_ex` on the returned object. The latter clears both the sign and top fields. The importer’s public wrapper at `0x3a690c` selects big endian and unsigned before jumping to the local implementation at `0x3a6918`. [Existing arithmetic interpreter](../client-p384/equation.py) · [Selected client profile](../../experiments/arm64-client/README.md)

## What was checked

The proof executes the linked AArch64 instructions with symbolic input bytes. LLVM decodes each instruction from the authenticated ELF. The interpreter models 32-bit zero extension, register-width condition flags, conditional increments, bitfield insertions, shifted operations and byte and limb memory operations. Stack, input, descriptor and limb-array addresses are represented by region and relative offset. For each successful return it checks the exact read offsets, exact writes to limbs zero through `top-1`, descriptor capacity, magnitude, normalized top, sign, destination pointer, stack restoration and AAPCS64 callee-saved registers. Data outside the active limb count has no influence on the result. [Instruction interpreter](machine.py)

A separate solver query proves that the 49 leading-zero cases cover every 384-bit value. Each case runs for a fresh destination, sufficient existing capacity and a destination requiring growth. The zero-input case has no expansion in any mode. Every case checks that its premises are satisfiable and that violating any semantic branch decision or output property is unsatisfiable. Output magnitude is compared with the concatenation of the original input bytes in their original order. Five instruction mutations in the proof input admit counterexamples for byte placement, high-byte shift, sign, normalized top and the zero fast path.

The native replay runs the original PT_LOAD image under QEMU. It tests every leading-zero count and the published SHA-384 digest of `abc` on fresh, previously six-limb and `BN_CTX_get` objects. The host independently compares all 48 magnitude bytes and the top/sign fields on all 150 returns. [Native harness](fixture.c) · [Replay driver](native.py)

## Conditions and replay

The input must be readable and stable. The 96-byte stack frame, BIGNUM descriptor and any required limb array must be correctly aligned, nonoverlapping and accessible without address wraparound. Reused objects have valid OpenSSL layout and nonnegative capacity, and the context’s scratch slots are distinct. Successful allocation supplies a fresh zeroed 24-byte descriptor. Successful expansion supplies enough writable limbs in the same descriptor, preserving the input and unrelated objects. These are allocator and memory contracts. The theorem covers successful import. The earlier callback proof covers the error outcome when digest import returns null. Modular inversion, products, reduction and point arithmetic retain their separate helper contracts.

From the repository root with the pinned solver, LLVM 19.1 AArch64 disassembler, installed offline Cargo sources, an AArch64-capable Clang, LLD and QEMU, run

```sh
source scripts/env.sh
python proof/client-p384-import/check.py /path/to/nitro-client \
    --clang clang --lld ld.lld --qemu qemu-aarch64 > /tmp/p384-import.json
cmp /tmp/p384-import.json proof/client-p384-import/evidence.json
```

The selected ELF SHA-256 is `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. The receipt includes the selected routine bytes, predecessor articles, OpenSSL source files, verifier and observed native result digest. [Evidence](evidence.json)
