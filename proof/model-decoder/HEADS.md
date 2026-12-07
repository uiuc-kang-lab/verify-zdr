# Layer-zero head normalization and rotary embedding

At `Decoder::step` PC `0xb3ef44`, all 2,048 query words and 1,024 key words hold the normalized, rotated layer-zero results for the input token and position. All 1,024 value projection words are preserved. This holds for every legal position from 0 through 2,047 on both recorded service ELFs, under the same approved-weight, memory and FPCR premises as the preceding projections. [Projection return and its premises](MATVEC.md) · [Verification receipts](head-evidence.json)

| Projection | Heads × width | First word in Decoder | BF16 norm weight bytes in packed checkpoint |
| --- | --- | --- | --- |
| Query | 16 × 128 | 8,296 | 323,749,888 through 323,750,143 |
| Key | 8 × 128 | 16,488 | 323,750,144 through 323,750,399 |
| Value | 8 × 128 | 20,584 | Preserved throughout this interval |

The query loop calls the linked norm at one site 16 times. The compiler emitted eight distinct key call sites. At each call, the input holds an untouched projected head, the descriptor at `SP + 248` selects the correct 256-byte BF16 coefficients, and the output is 128 words at `SP + 272`. The same native routine handles widths 128 and 1,024. At width 128, it executes 16 groups of eight squares, adds each square in lane order, divides by 128, regularizes, calls the checked integer square root and writes all 128 scaled words. Its stack and register checks include every distinct caller return address. [RMSNorm implementation and arithmetic](RMSNORM.md) · [Parameterized whole-routine checks](check_norm_body.py)

For each channel `j = 0..63`, let `L` and `R` be normalized words at indices `j` and `j + 64`. Let `s` and `c` be the binary32 values stored at table indices `2*(64*position + j)` and `2*(64*position + j) + 1`. The canonical results of the two stored words are
`sub(mul(L,c), mul(R,s))` and `add(mul(R,c), mul(L,s))`. Each operation rounds separately in binary32. The checker covers 15 four-channel SIMD groups followed by four scalar channels per head. It checks that each output word is written once and counts all coefficient loads. [Source head equations](../../src/transformer.rs) · [Linked caller transitions](head_path.py)

The linked table is a read-only ELF mapping at `0x5f0af0`. All 262,144 little-endian words match the source initializer. Runtime rotation uses these recorded constants. Accuracy relative to ideal real sine and cosine, including the offline generator's approximation error, remains open. [Source table](../../src/rope_data.rs) · [Source lookup](../../src/rope.rs)

## Verification and premises

The checker replays the projection proof, then uses Z3 to establish the position-dependent native register and stack values and the bounds for all heads. It executes 7,466 caller instructions over symbolic input and weight words, applying the reusable 128-word callee result at each of the 24 calls. An independent head-by-index specification is compared to the resulting expression for every stored word. Z3 checks the separate full-width reduction, square-root argument and output dataflow. cvc5 checks commutativity of IEEE binary32 addition under round-to-nearest-even, including signed zeros, for the compiler’s upper-half operand order. [Native checker and negative controls](check_heads.py)

The result uses the published operand and NaN canonicalization model for FPCR `0` or `0x02000000`. It requires readable immutable model and table bytes, a writable aligned stack, mapped decoder storage, disjoint input and output regions as identified for the calls, and intact linked code. The next native proof follows the K/V append into the attention call. The deployed thread’s FPCR, FPSR flags and attention calculation remain outside this result. [Native K/V cache append](KV.md) The transition decoders, SMT solvers and the source equations transcribed into the checker are part of its trusted basis. [FP contract](norm_fp.smt2)

The independent QEMU comparator uses the approved full checkpoint and rounds each arithmetic operation to binary32. It runs three token/position pairs on each of the two service images and two CPU profiles. Position zero uses the constructed state unchanged. The fixture seeds the public position and capacity fields at the decoder entry for positions 1 and 2,047 and stops before cache access. Together these runs compare 36,864 normalized words, 36,864 rotated words and 12,288 preserved value words. Twelve deliberate instruction changes fail at the intended output, call, loop or position-address checks. [Execution fixture](head_vectors.py) · [Checked results](head-evidence.json)

```sh
source scripts/env.sh
python3 -m pip install cvc5==1.4.2 numpy
python3 proof/model-decoder/check_heads.py /path/to/nitro-service --controls
OPENBLAS_NUM_THREADS=1 python3 proof/model-decoder/head_vectors.py \
  /path/to/nitro-service /path/to/weights.bf16 \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
