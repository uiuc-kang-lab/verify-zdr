# From the embedding row to the first RMS normalization

On both selected Nitro ARM64 images, the first normalization consumes the complete 1,024-word activation returned by the BF16 embedding and the first 1,024 BF16 weights of layer zero. The embedding returns at `0xb3ddf4`. The BF16 caller branches through `0xb3e3b8`, calls `transformer::norm` at `0xb3e3f0` and enters the function at `0xb3a6c0`. Its return address is `0xb3e3f4`. The call at `0xb3df48` belongs to the FP32-byte path. [Source layer](../../src/decoder.rs) · [Embedding proof](EMBEDDING.md) · [Norm symbol](norm-call-layout.json)

| Register at the first BF16 norm entry | Value |
| --- | --- |
| X0 | `Decoder + 104`, first byte of the 4,096-byte embedding result |
| X1 | 1,024 input FP32 words |
| X2 | `SP + 272`, address of a three-word weight descriptor containing tag 2, `model + 311164928` and byte length 2,048 |
| X3 | `Decoder + 4200`, first byte of the separate 4,096-byte normalization output |
| X4 | 1,024 output FP32 words |

The valid caller path requires a token below 151,936, exactly 151,936 logits slots and a position below the decoder capacity. The model passes its length guard for the embedding table at 311,164,928 bytes. Before entering the norm, the caller checks the end of **the entire first layer** at byte offset 342,626,816. A declared length from 311,164,928 through 342,626,815 reaches the linked Rust slice-failure helper with the start, end and declared length in X0–X2. Equality at the upper boundary admits the call. The approved packed checkpoint is 1,192,099,840 bytes. [Native paths and obligations](check_norm_call.py) · [Packed model identity](../../assurance/evidence/encrypted-model-linux-2026-11-28.json)

The checker symbolically interprets the 46 linked caller instructions from normal `Decoder::step` entry to the embedding call. It uses the existing kernel-checked `CANDIDATE_BF16_EMBED_RETURN` contract. This establishes the activation and preserves the decoder owner, auxiliary base and saved position needed by the next segment. The checker assigns fresh values to every caller-saved general register and flags after embedding. It follows all 86 subsequent caller instructions to the first norm. That segment writes only to the active caller stack. For every lane, the activation bytes entering the norm still equal the BF16 expansion from the selected token row and the weight bytes still come from the immutable owned model. [Instruction interpreter](norm_call_path.py) · [Embedding subroutine theorem](embedding_return.ml) · [Source ownership and deployment approval](../../docs/service-composition.md)

## Verification and scope

Z3 refuted 44 bit-vector counterexample queries and seven alignment, separation and byte-address preservation queries on each ELF. The latter use the 16-byte-aligned incoming stack, aligned decoder, disjoint nonwrapping storage and an intact read-only instruction image. They also check the stack alignment and separated input, output and spill regions required by the embedding theorem. Fifteen instruction mutations produced satisfiable counterexamples to their named properties, including a write into the live activation, accepting a truncated model and taking the wrong normalization target. These results use the AArch64 instruction subset implemented by the checker and the previously verified embedding theorem. [Evidence](norm-call-evidence.json)

The QEMU fixture runs the real constructor and complete decoder entry. Breakpoints inspect the embedding return, the norm entry and the BF16 norm return. On the original and framed ELF, QEMU's `max` and `cortex-a53` profiles each checked seven checkpoint rows, the exact layer boundary, and two short-length errors. For all 32 returned rows, the fixture compared every input and weight byte and all 1,024 output words with an independent reference that rounds each operation to binary32. The four exact-boundary and eight error cases change only the fixture's stored model length after embedding. [Native fixture](norm_call_vectors.py)

The production mapping, loader's immutable ownership and deployment approval remain upstream premises. The 86-instruction segment contains no intervening allocation or helper call. The entry result supplies the inputs to the machine proof of all 1,024 normalized output words under explicit FPCR settings. The checkpoint comparisons here cover the recorded rows. [Norm body and integer square root](RMSNORM.md) [Source normalization](../../src/transformer.rs) · [Float model](../../src/native_float.rs)

```sh
source scripts/env.sh
python3 proof/model-decoder/check_norm_call.py /path/to/nitro-service --controls
python3 proof/model-decoder/norm_call_vectors.py /path/to/nitro-service /path/to/weights.bf16 \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
