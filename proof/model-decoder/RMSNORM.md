# First BF16 RMSNorm on the selected ARM64 service

For every valid token and each of its 1,024 output lanes, the first linked `transformer::norm` returns the source normalization value after the source's NaN canonicalization. This result assumes the approved model bytes in immutable memory, the caller's separated and mapped buffers, and the floating-point environment below. On both selected service ELFs the result is stored at `Decoder + 4200` and execution returns to `0xb3e3f4`. The input is the embedding at `Decoder + 104`. The BF16 weight slice starts at model byte 311,164,928. [First call and memory provenance](FIRST-NORM.md) · [Source normalization](../../src/transformer.rs)

Let `x[i]` be the input word and `w[i]` the layer-zero weight formed by loading a little-endian 16-bit word and shifting it left by 16 bits. The following equations specify the raw binary32 operation order. Each multiplication, addition and division rounds separately. The square root uses the linked source integer algorithm.

```text
s[0] = +0
s[i+1] = add(s[i], mul(x[i], x[i]))
v = add(div(s[1024], 1024.0f), binary32_from_bits(0x358637bd))
scale = div(1.0f, sqrt_bits(v))
out[i] = mul(mul(scale, x[i]), w[i])
```

The linked reduction loads eight words per iteration, squares them in two 4-lane SIMD operations and adds all eight products in their original lane order. It executes 128 iterations. The weight loop reads two bytes and stores one binary32 word on each of its 1,024 iterations. The proof checks every read and write in the norm body, its 64-byte stack frame, the restoration of X19–X30 and SP, and the original return address. [Instruction transitions](norm_body.py) · [Trace checker](check_norm_body.py)

## What was checked

- The checker authenticates both ELF files and the 788-byte norm and 896-byte square-root symbols. It reruns the preceding first-call checks. It executes all 23,082 dynamic instructions in the norm body using the AArch64 operations needed by this path. Two independently constructed term tables describe the machine and the recurrence. Z3 checks that the reduction, the square-root argument and **all 1,024 outputs** agree for arbitrary input words, weight bytes and arithmetic operations. These dataflow checks establish the exact grouping and operand order. [Replay and results](norm-body-evidence.json)
- The scalar floating-point interpretation uses IEEE binary32 round-to-nearest, ties-to-even with gradual underflow. The modeled ARM FPCR is either `0` or `0x02000000`, selecting legacy NaN processing or Default NaN. Exceptions are masked, FZ is clear and alternative handling is disabled. The raw result model accounts for ARM signalling-NaN priority, quieting and default results for invalid operations. Z3 checks agreement with the canonicalized source operation for addition, multiplication and division, including the reversed operand order of the first scaling multiply. The contract preserves signed zero. The result concerns output values and does not specify FPSR flags. [ARM value model](norm_fp.smt2) · [Source float contract](../../src/native_float.rs)
- The actual call reaches `sqrtf` at `0xb3b7f0`. The specialized decoder and solver cover all 224 instructions across its possible paths. They check signed zero, NaNs, negative inputs, positive infinity and positive finite inputs, including every subnormal leading-bit class. The normalizer agrees with the source's 23 bounded steps. The first search bit and each of the remaining 23 choices agree with the source's integer square-root search. Exact integer bounds justify nonwrapping products, the interval containing the floor root, and the final midpoint comparison. Both exponent-carry exits are checked. This helper writes no memory and preserves the caller's callee-saved registers. [Machine semantics](norm_sqrt.py) · [Integer proof](check_norm_sqrt.py) · [Source bit algorithm](../../src/sqrt.rs)
- Twelve norm mutations have concrete arithmetic or register counterexamples. Eight square-root mutations admit counterexamples in their selected symbolic obligations. In a separate execution test, the actual linked norm and sqrt ran 72 calls over both ELFs, the QEMU `max` and `cortex-a53` profiles, and both FPCR settings. An independent exact-rational comparator checked 73,728 output words, neighboring canaries and the returned FPCR. Inputs exercise NaN payloads, infinities, signed zeros, subnormal values, overflow and order-sensitive sums. The earlier whole-decoder fixtures additionally run real checkpoint rows through the first norm. [Native fixture](norm_body_vectors.py) · [Value comparator](norm_reference.py) · [Checkpoint executions](norm-call-evidence.json)

The source equations are transcribed into the checker, which records the hashes of the source model files. The trusted basis includes the purpose-built instruction decoders, their architectural interpretation, Z3, mapped nonwrapping memory and the authenticated instruction image. The deployed thread’s inherited FPCR and the source's global `native_model()` premise for other operations remain open. Native attention, the remaining layer computations and the final logits remain open.

```sh
source scripts/env.sh
python3 proof/model-decoder/check_norm_body.py /path/to/nitro-service --controls
python3 proof/model-decoder/norm_body_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
