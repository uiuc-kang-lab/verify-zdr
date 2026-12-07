# From the packed BF16 model to the first decoder activation

On the two selected ARM64 Nitro service images, a successful BF16 decoder with token `t < 151936`, 151,936 logits slots and `position < capacity` passes its own weight pointer to `Weights::embedding`. When that call returns, the 1,024 words starting at `Decoder + 104` are the token's embedding row. For lane `i`, the little-endian FP32 word contains the following bits, where `model` denotes the constructor's immutable weight bytes. [Native constructor](README.md) · [Linked symbol bindings](embedding-layout.json)

```text
offset = 2 * (1024 * t + i)
bits   = (model[offset] << 16) | (model[offset + 1] << 24)
```

The caller checks the token, logits length and context position in that order. From normal `Decoder::step` entry at `0xb3dcfc`, 46 instructions on the successful path construct a temporary slice of the first 311,164,928 bytes of the 1,192,099,840-byte packed model. The `BL` at `0xb3ddf0` sets the source descriptor, token, destination and width for `Weights::embedding` at `0xb3a488`. Its return address is `0xb3ddf4`. Out-of-range tokens, incorrect logits lengths and exhausted contexts return discriminants 3, 4 and 2 respectively. These error results are covered by execution tests. [Caller judgment](embedding_call.ml) · [Native fixtures](embedding_vectors.py)

The loop reads exactly two bytes per lane and writes one four-byte word. It preserves every previously completed lane. Its conditional back edge is taken exactly when the next lane index is less than 1,024. The last possible read in the model is byte 311,164,927. Each result keeps both input bytes, including NaN payloads and the sign of zero. This instruction path uses integer byte loads, shifts, a bitwise OR and a word store. [Complete 1,024-lane loop judgment](embedding_row.ml) · [Single iteration](embedding.ml) · [Decoded instruction transitions](embedding_paths.py)

## Proof and model approval

The stock HOL Light AArch64 model checks five native judgments. The first covers the normal caller entry through the linked call. The second covers the conversion body for an arbitrary lane, including both bounds checks, the output word, both cursor updates, the exit flag and the four-byte write frame. The third proves by induction that all 1,024 lanes at the real loop exit match an arbitrary immutable source row. The fourth composes the slice guard and full loop from the embedding entry through its return, restoring the original stack, frame pointer and link register. The fifth connects the actual caller to that subroutine. Starting at the first instruction of `Decoder::step`, it proves the entire activation at the original continuation, with the caller’s stack restored to its active frame. [Subroutine theorem](embedding_return.ml) · [Complete initial activation theorem](embedding_activation.ml)

A separate decoder feeds the function entry, loop, branch and return instructions to Z3. Its 32 counterexample queries cover the saved frame, row setup, the first invalid row, the induction step, preservation of earlier words and other bytes, the exit and the file and activation bounds. Each of ten opcode mutations produces a satisfiable counterexample to its named property. [Kernel replay](check_embedding_kernel.py) · [Loop and mutation checks](check_embedding.py) · [Evidence](embedding-evidence.json)

The source startup theorem binds the deployment offer's expected digest to the owned weight bytes borrowed by the producer when the client approves that offer. Applying the machine result to that model requires the detached ARM64 load image, ordinary mapped and separated stack, decoder and weight storage, and a stable read-only mapping containing the same owned bytes at the constructor's returned pointer. The loader's exact copy, hash implementation and deployment approval retain their existing scope. The source decoder identifies the canonical representation of this row with the hidden activation entering layer zero. The subsequent 28 layers, FP arithmetic and logits have separate native obligations. The selected embedding routine accesses a token-dependent address. [Startup and approval](../../docs/service-composition.md) · [Source decoder](../../src/decoder.rs) · [Source weight interpretation](../../src/weights.rs)

## Native replay

The QEMU harness reuses the original ELF load segments and verifies their contents after linking. It checks all 65,536 BF16 encodings and nine complete rows from a read-only mapping of the digest-checked Qwen3 checkpoint. Seven further inputs exercise the three caller errors and their priority. In three more cases it calls the real constructor with the full model, a valid one-position cache and mapped logits. A local debugger breakpoint reads the complete activation from the first instruction after the embedding returns, before any transformer layer runs. Both service images passed on QEMU's `max` and `cortex-a53` CPU profiles, for 332 cases. [Guest harness](embedding_fixture.S) · [Breakpoint observation](embedding_breakpoint.py) · [Model identity](../../assurance/evidence/encrypted-model-linux-2026-11-28.json)

```sh
source scripts/env.sh
python3 proof/model-decoder/check_embedding.py /path/to/nitro-service --controls
python3 proof/model-decoder/embedding_vectors.py /path/to/nitro-service /path/to/weights.bf16 \
  --clang clang --lld ld.lld --qemu qemu-aarch64
python3 proof/model-decoder/check_embedding_kernel.py /path/to/nitro-service \
  --tools /path/to/pinned-tools --sha256 "$SERVICE_ELF_SHA256"
```
