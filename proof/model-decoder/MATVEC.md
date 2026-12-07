# Native BF16 matrix-vector projections

After the first RMSNorm returns, the selected ARM64 service computes every query, key and value projection for layer zero. All three calls use the same 652-byte `decoder::matvec` at `0xb3f6b4` and the same 1,024 normalized input words at `Decoder + 4200`. The checker replays the earlier embedding, caller and normalization results on the supplied ELF and follows the linked setup instructions between the three calls. [Preceding normalization](RMSNORM.md) · [Caller proof](matvec_caller.py)

| Projection | Call | First weight byte in packed model | Bytes | Rows | Output offset in Decoder |
| --- | --- | ---: | ---: | ---: | ---: |
| Query | `0xb3e418` | 311,166,976 | 4,194,304 | 2,048 | 8,296 |
| Key | `0xb3e450` | 315,361,280 | 2,097,152 | 1,024 | 16,488 |
| Value | `0xb3e480` | 317,458,432 | 2,097,152 | 1,024 | 20,584 |

At `0xb3e484`, all 4,096 output words are available together. Each equals the corresponding source `matrix` value after NaN canonicalization. The normalized input, packed model and earlier outputs survive subsequent calls. This uses the first-layer model-length check and the verified immutable model mapping. [Weight and layer source](../../src/weights.rs) · [Layer-zero execution](../../src/decoder.rs) · [Checks and recorded receipts](matvec-evidence.json)

## Reusable operator

The checked BF16 branch takes a tag-2 descriptor with exactly `2 × rows × columns` mapped weight bytes. It applies to any positive row count and any positive column count divisible by eight, subject to nonwrapping addresses and byte extents. It requires mapped input, output, the 24-byte descriptor and a 16-byte aligned stack spill. Output and spill writes must preserve the read-only input, weights and code. The concrete caller additionally separates the descriptor from every output and discharges these memory conditions relative to its mapped decoder, stack and model.

The native routine starts eight independent binary32 sums at positive zero for each row. For each consecutive group of eight columns, `LD2` splits 16 packed bytes into low and high byte vectors. The widening and shift instructions construct each BF16 value as the high half of an FP32 word. The routine multiplies each weight by its corresponding input, rounds the product, and adds it to that lane's sum. After the last group it folds lanes 0 through 7 from positive zero and stores exactly one word. The first multiply operand and first final-add operand are reversed relative to the source. Their canonicalized results agree for all binary32 inputs. [Source lane and reduction definitions](../../src/weights.rs) · [ARM instruction transitions](matvec_machine.py)

The checker verifies the base case, group transition, row transition and exit with symbolic registers, one byte-addressed memory array and arbitrary FP operations. For every row and group it checks all eight updated lane values, the two source ranges, the next cursors and the exact branch conditions. A symbolic target row and group is visited exactly once. The integer rank decreases on each loop, every weight access remains within the row-major matrix, and a byte outside the current output word retains its value. The original stack pointer, frame pointer and link register are restored. A failing native slice guard is followed through the call to the linked bounds-failure helper. [Inductive obligations and semantic instruction mutations](check_matvec.py)

The floating-point interpretation requires FPCR equal to `0` or `0x02000000`, enabling round-to-nearest-even, gradual underflow and masked exceptions. Both ARM NaN modes are covered. The numerical result preserves signed zero. FPSR flags and deployment establishment of FPCR remain outside the value proof. The verification uses the repository's purpose-built AArch64 transition model and Z3. The next proof follows all layer-zero query and key heads through normalization and rotary embedding. Attention, the remaining layers and logits still require executable refinement. [Head normalization and rotary embedding](HEADS.md) [Floating-point contract](norm_fp.smt2)

## Executions

The complete checkpoint fixture runs the unmodified linked constructor, decoder entry, normalization and all three projection calls for tokens 0, 17 and 151,935 on both selected ELF images and the QEMU `max` and `cortex-a53` profiles. A NumPy reference reads the authenticated packed checkpoint, computes separate binary32 products and additions for each lane, and compares every output bit after each call and at the common return. Twelve complete executions compared 49,152 Q/K/V words. Another 32 direct executions exercised both FPCR modes and checked output words and canaries. One case distinguishes separate multiplication and addition from fusion, and another distinguishes the eight-lane fold from a serial dot product. [Execution fixture and independent comparators](matvec_vectors.py)

```sh
source scripts/env.sh
python3 proof/model-decoder/check_matvec.py /path/to/nitro-service --controls
OPENBLAS_NUM_THREADS=1 python3 proof/model-decoder/matvec_vectors.py \
  /path/to/nitro-service /path/to/weights.bf16 \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
