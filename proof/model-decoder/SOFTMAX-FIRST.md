# Attention softmax at the first position

At position zero every attention head has one score. At the native softmax return cut `0xb3b250`, the stored probability is binary32 **1.0 for every finite score**, including subnormals and both signed zeros. For either infinity or any NaN bit pattern the stored word is the quiet NaN `0x7fc00000`. The result covers both recorded ARM64 service images with FPCR `0` or `0x02000000`. [Source softmax equations](../../src/attention_kernels.rs) · [Results and input identities](softmax-first-evidence.json)

The proof begins at the linked maximum loop at `0xb3b07c`. Two satisfiable cases cover all 32-bit input words. Z3 proves that subtracting the selected maximum yields exactly positive zero for every finite score and a NaN for every nonfinite score. For the latter case the exponent instruction interpreter carries an arbitrary NaN payload through the move, mask and unsigned comparison. The branch then writes the explicit quiet NaN constant. For the finite case the interpreter executes the linked range reduction, polynomial and power-of-two scaling on the zero difference. Both paths continue through the accumulator, scalar divide and final store. The positive-zero sign matters to this proof and has its own counterexample check. [FP partition](softmax_first.smt2) · [Linked scalar arithmetic](softmax_scalar.py) · [Cut and mutations](check_softmax_first.py)

The entry contract has X2 equal to zero, X16 equal to one, X5 pointing to the writable score, and stack words at offsets 16 and 24 equal to zero and one. The score and stack do not alias. The checker extracts the eight FP constants and two stack coefficients from the linked setup and uses their values at entry. The proof assumes intact code, the stated FP environment and ordinary binary32 instruction semantics. The result model ignores sticky FPSR flags. The source exponential is a range-reduced polynomial with explicit saturation and NaN handling. Its accuracy against the real exponential is a separate question. [Source exponential](../../src/native_float.rs) · [Worker FPCR proof](../machine/fp-controls/README.md)

An independent QEMU fixture starts at the original linked instructions and reads the result at the return cut. Across both service images, two CPU models and both NaN modes, it checks 112 calls with 14 raw score patterns, the surrounding stack bytes and preserved registers. [Fixture](softmax_first_fixture.S) · [Execution and reference](softmax_first_vectors.py)

```sh
source scripts/env.sh
python3 proof/model-decoder/check_softmax_first.py /path/to/nitro-service --controls
python3 proof/model-decoder/softmax_first_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
