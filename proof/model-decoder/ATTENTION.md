# Linked grouped-query attention scores and value accumulation

On the two selected ARM64 service images, the 2,344-byte `decoder_attention::run` at `0xb3ade0` computes each score for all 16 query heads and all times through the current position. It uses 128 input channels, selects key/value head `head / 2`, and returns 2,048 attention outputs. The result below describes the returned output word in terms of the probability words the linked softmax actually produced. [Incoming native decoder and cache state](KV.md) · [Proof evidence](attention-score-evidence.json)

The inlined softmax now has a numerical proof for all supported positions. Composing it with the score and value paths below gives all 2,048 source-defined attention outputs through return, up to NaN canonicalization. [Compiled softmax and complete attention return](SOFTMAX.md)

For query head `h`, time `t`, channel `i`, and layer `l`, let `k = (28*t + l)*2048 + (h/2)*128`, using integer division. The native loop computes
```text
d[0] = +0
d[i+1] = add(d[i], mul(cache[k+i], query[128*h+i]))
score[t] = div(d[128], binary32_from_bits(0x413504f3))
```
The cache words are read directly as binary32 patterns. The scalar divisor is the result of running the real integer `sqrtf` on 128.0. Every product and addition rounds separately in channel order. The code generates eight products at a time and folds their lanes serially. For each head, all `position + 1` scores are present at `0xb3b07c`, immediately before softmax overwrites the shared score buffer. [Native score and scale checks](check_attention_scores.py) · [Source specification](../../src/decoder_attention.rs)

At `0xb3b250`, let `w[t]` be the actual softmax output for that head. The linked code initializes all 128 output words to positive zero. For each increasing `t` and channel `i` it stores `add(previous[i], mul(cache[k+1024+i], w[t]))`. All sixteen heads finish before the original return, which restores SP, LR, X19–X29 and the low 64 bits of SIMD registers V8–V15. The selected decoder receives success tag 255 at `0xb3f044`. [Decoded ARM transitions](attention_path.py)

## Bounds and softmax frame

The score and value proofs apply for every layer 0–27, head 0–15 and legal position 0–2,047 with sufficient written cache records. The linked caller reaches this interface for layer zero. The proof assumes an active valid cache with width 2,048, 28 layers and capacity at most 2,048. It also requires mapped, nonwrapping, separated storage for the descriptor, cache, 2,048-word query, scores and output arrays, and an aligned stack with the 304-byte local frame and incoming ninth argument. Under the documented FPCR modes, source comparisons canonicalize NaNs and preserve signed zero. [FP32 arithmetic](RMSNORM.md) · [Linked worker setup and platform FPCR premise](../machine/fp-controls/README.md)

The softmax begins with a maximum pass and then a sum and exponential pass. The last pass divides in eight-word SIMD groups with a scalar tail. The frame proof establishes their termination, exact score addresses and that every other memory byte survives. All six control paths through the inlined exponential reach the common sum/store. These results support the score and weighted-value conclusions for **every** head without an assumption that softmax returns or preserves its caller. At position zero the probability is 1.0 for a finite score and canonical quiet NaN for either infinity or a NaN. The numerical proof covers every longer legal history using the source exponential, denominator and divisions. [Softmax loop and footprint checks](softmax_frame.py) · [All-position numerical proof](SOFTMAX.md) · [First-position probability](SOFTMAX-FIRST.md) · [First-position returned bits](FIRST-ATTENTION-VALUE.md)

## Reproduction

The symbolic checker authenticates both routines, replays the cache-entry proof, checks AArch64 control decisions with Z3, compares the complete 128-lane expression graphs with independent recurrences, and proves the integer index, range and termination facts. Fourteen instruction mutations fail at the intended score, value, address or loop check. The five floating-point wiring mutations also produce differing finite numerical outputs. [Native checker and mutations](check_attention_scores.py)

The QEMU fixture runs checkpoint tokens 0, 17 and 151,935 at positions 0, 8 and 2,047, respectively, with two CPU profiles on each recorded image. Position zero uses the native constructed cache. At the other positions the fixture seeds valid metadata and sparse prior records and obtains the current record from the actual projection and rotation code. An independent binary32 comparator computes the source exponential approximation as well as the scores, probabilities and outputs. Twelve executions match all 131,712 score words, all 131,712 probability words and all 24,576 returned attention words. [Execution fixture](attention_vectors.py)

```sh
source scripts/env.sh
python3 -m pip install cvc5==1.4.2 numpy
python3 proof/model-decoder/check_attention_scores.py /path/to/nitro-service --controls
OPENBLAS_NUM_THREADS=1 python3 proof/model-decoder/attention_vectors.py \
  /path/to/nitro-service /path/to/weights.bf16 \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
