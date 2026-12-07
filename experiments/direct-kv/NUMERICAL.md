# Numerical verification of the direct K/V candidate

On the opt-in ARM64 executable with SHA-256 `46d3c77da338790665bc581297d5679685667d941b7397a1d9dc36ee339595ea`, a valid BF16 decoder call passes the correct token and packed model slice to embedding. Its first layer reads that activation, normalizes it and passes the resulting 1,024 words to the query, key and value matrices. The native matrix calls select 2,048 query outputs, 1,024 key outputs and 1,024 value outputs with the corresponding packed weight slices. The same per-layer call instructions satisfy these contracts for any of the 28 layers when their documented live inputs hold. [Caller checks](numerical_caller.py) · [ELF bindings](numerical-layout.json) · [Qualification evidence](numerical-evidence.json)

| Routine | What the linked instructions establish |
| --- | --- |
| BF16 embedding at `0xb3a4c8` | For any accepted token, each of the 1,024 output words has the corresponding little-endian BF16 weight in its high 16 bits. Earlier output lanes and bytes outside each word survive. |
| Integer square root at `0xb3f3d4` | The class split, significand search, rounding and return implement binary32 square root, including signed zeros, subnormals and NaN quieting. All direct branches stay within this relocated routine. |
| BF16 RMSNorm at `0xb3a848` | On both 128- and 1,024-lane inputs, every executed instruction from entry through return agrees with the serial sum of squares, regularized square root and BF16 weighted output. The proof checks the full read/write footprint and original nonvolatile register values. |
| BF16 matrix product at `0xb3f754` | For positive row counts and positive widths divisible by eight within the mapped extents, each group advances eight independent rounded multiply/add chains. Their ordered final fold writes one result per row. |
| SiLU at `0xb3ab78` | Both SIMD and scalar paths implement the source gate and up-vector expression under the checked piecewise exponential and binary32 laws. The counted loop and frame checks cover the 3,072-wide feed-forward call shape. |
| Attention at `0xb3af84` | From the linked score-loop cut, 16 iterations read all 128 query and key words. Their serial sum is divided by the native square root of 128 and stored at the time index. The output-zeroing cut initializes 128 lanes to positive zero. The value cut reads the probability at that index and performs exactly one weighted update per lane. Its back edge is taken exactly when another history record remains. |

The native public-entry path establishes the model descriptor, working frame and return address. From the actual embedding return, the caller establishes layer zero and the vector pointers used by the normalization and projections. The checker discharges the model and decoder extents, separation of the three outputs and preservation of the normalized input. Source-to-machine arithmetic assumes round-to-nearest-even, gradual underflow, disabled FP exceptions and stable FP control. The model covers either Default NaN setting and compares arithmetic results after source NaN canonicalization. BF16 row copying preserves all input bit patterns directly. The machine checks assume valid nonwrapping, separated code, stack, model and mutable buffers, exclusive execution and the stated BF16 descriptor and published history bounds. [Numerical checker](check_numerical.py) · [Attention cuts](attention_lanes.py) · [Floating-point interpretation](../../proof/model-decoder/norm_fp.smt2)

QEMU executed 52 complete arithmetic calls using the candidate's linked segments, split evenly across the `max` and `cortex-a53` CPU profiles. Thirty-six RMSNorm calls checked all 1,024 raw output words, the two adjacent canaries and FP control. Sixteen matrix calls included inputs that distinguish a fused multiply/add and a scalar linear fold from the actual reduction order. The separate full-checkpoint comparisons in the preceding qualification cover the candidate's normal decoder on two public tokens. [Arithmetic fixtures](numerical_vectors.py) · [Full-model comparisons](NATIVE.md)

The historical executables retain their original proof identities. A subsequent replay covers complete bounded attention, its control flow, memory routing, softmax and return to the output projection. The feed-forward and final-logit proof also covers both residuals, raw NaN canonicalization and the public return. The rotary proof now covers the query and key heads. A strict source induction and native header checks now cover all layers from public entry to normal return. [Successful decoder step](COMPLETE-STEP.md) [Head transforms](ROTARY.md) [Feed-forward and public logits](DECODER-TAIL.md) [Bounded attention](ATTENTION.md) The local numerical results do not authorize deployment or establish whole-session erasure. [Historical decoder composition](../../proof/model-decoder/DECODER-STEP.md) · [Direct cache publication](NATIVE.md)

## Replay

Rebuild the candidate with the toolchain and working directory recorded in the native qualification. The numerical checker needs Python, Capstone 5.0.6 and the pinned Z3. The fixtures also use Clang, the LLD driver and QEMU with AArch64 userspace emulation.

```sh
source scripts/env.sh
elf=/path/to/direct-target/aarch64-unknown-linux-musl/release/nitro-service
python3 experiments/direct-kv/check_numerical.py "$elf" --controls
python3 experiments/direct-kv/numerical_vectors.py "$elf" --clang clang --lld lld --qemu qemu-aarch64
```
