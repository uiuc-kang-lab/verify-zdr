# Feed-forward block and layer increment on the compiled decoder

On both recorded ARM64 service images, the native layer-zero FFN consumes the 1,024 words returned by feed-forward RMSNorm and produces the complete next hidden vector at `Decoder + 104`. It takes the real backedge to `0xb3ded4` with the next layer index set to one. The checker replays the linked attention probabilities, output projection, residual and normalization before the FFN. This covers valid positions 0–2,047 with the incoming cache history required by the decoder. [Attention probabilities](SOFTMAX.md) · [Feed-forward normalization input](OUTPUT-PROJECTION.md) · [Proof results](ffn-evidence.json)

| Linked call | Matrix shape (output rows × input columns) | First BF16 element relative to this layer | Destination |
| --- | ---: | ---: | --- |
| Gate at `0xb3f1d4` | 3,072 × 1,024 | 6,293,760 | `Decoder + 36968` |
| Up at `0xb3f1fc` | 3,072 × 1,024 | 9,439,488 | `Decoder + 49256` |
| Down at `0xb3f238` | 1,024 × 3,072 | 12,585,216 | `Decoder + 32872` |

Each matrix uses the checked BF16 expansion, eight separately rounded binary32 accumulation chains, and ordered final fold. All three descriptors have 6,291,456 bytes. The second residual adds each projected word to the matching hidden word in 128 groups of eight. The proof checks both addends, the exact byte stores, the loop exit, and the next-layer branch. [Linked matrix kernel](MATVEC.md) · [Caller and layer backedge](ffn_caller.py)

## SiLU values

The linked 1,036-byte `transformer::silu_mul` computes the source expression `(g / (1 + exp(-g))) * up` with the source's separate rounding and its range-reduced polynomial exponential. At length 3,072 the native routine processes 767 SIMD groups and a four-word scalar tail. Both instruction sequences have independent checks for the NaN and saturation comparisons, signed rounding half, clamped exponent, two-stage reduction, eight Horner coefficients, power scaling, final divide and multiply. The vector code evaluates arithmetic on masked-off lanes. The proof follows its bit masks through the selects and covers all raw input and scale classes, including speculative exponent results discarded at the final select. [Vector and scalar lane proof](silu_lane.py) · [Classification equalities](silu_guard.smt2) · [Binary32 arithmetic laws](exp_fp_laws.smt2)

The loop and stack proof applies to separated equal-size inputs of any length at least eight and divisible by four, under its nonwrapping mapped-memory conditions. All original gate words are read and replaced in order, all up words are preserved, and the callee restores its incoming stack pointer, link and nonvolatile registers. Numerical comparisons use canonical quiet NaN, retain both zero signs and assume the selected FPCR modes with masked exceptions and gradual underflow. The proof covers the executable polynomial, including exceptional values. [Loop bounds and frame](silu_control.py) · [Source exponential](../../src/native_float.rs) · [FP environment](../machine/fp-controls/README.md)

## Layer scope

The checker verifies the native FFN suffix for any index 0–27 whose BF16 FFN entry has the proper layer pointer, published state, incoming normalized/hidden words, clear length-guard bit and saved caller slots. The model byte base is `311164928 + layer*31461888`. Under those conditions it takes the backedge exactly through index 26. At index 27 it enters the terminal normalization dispatch at `0xb3f28c` with X17 equal to 28. The decoder-entry proof supplies the FFN conditions for layer zero. The all-layer check carries the persistent caller state across the same native body for every layer and establishes each outgoing edge. [All-layer output](LAYER-OUTPUT.md) [Decoded control and geometry](check_ffn.py) · [Verified source layer](../../src/decoder.rs)

Twelve executions on the original and framed binaries use the authenticated checkpoint and the previously established cache fixtures. An independent calculation compared 135,168 gate, up, activated, down and final hidden words. Sixty-four additional full SiLU calls on QEMU `max` and `cortex-a53` span both FPCR settings, including saturation thresholds, signed zeros, subnormals, infinities, and signaling and quiet NaNs. All 196,608 canonical output words and all 64 up buffers matched. [Checkpoint fixture](ffn_vectors.py) · [Direct special-value executions](silu_vectors.py)

```sh
source scripts/env.sh
python3 -m pip install cvc5==1.4.2 numpy
python3 proof/model-decoder/check_ffn.py /path/to/nitro-service --controls
OPENBLAS_NUM_THREADS=1 python3 proof/model-decoder/ffn_vectors.py \
  /path/to/nitro-service /path/to/weights.bf16 --clang clang --lld ld.lld --qemu qemu-aarch64
python3 proof/model-decoder/silu_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
