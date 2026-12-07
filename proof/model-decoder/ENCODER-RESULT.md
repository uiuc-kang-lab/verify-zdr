# Normal chat prompt to native token result

On the two pinned services, the ordinary chat call at `0xb0b82c` invokes the linked encoder and receives its result at `0xb0b830`. For an admitted UTF-8 request, the encoder returns the production `encode_model` applied to the exact Qwen-formatted prompt. This result supplies the tokens used by the native caller. The integrated proof discharges the normalized-byte, piece-length and BPE-result premises of the earlier driver. [Machine replay](check_encoder_result.py) · [Verified induction](encoder_result_fold.rs) · [Receipt](encoder-result-evidence.json)

| Native result | Observable effect |
| --- | --- |
| Successful encoding | The output prefix contains the exact u32 token IDs. The published u64 count is their length. The unused output, scratch words and normalized bytes are zero. The encoder restores the caller's stack and register bank. |
| Encoding error | The error payload equals the production error, including when earlier pieces or added IDs already succeeded. The encoder clears all three output and scratch ranges. The outer chat caller publishes its tokenizer-error record and propagates the original error discriminant. |
| Successful service handoff | The producer supplies 2,048 prompt slots and a matching token limit. The 2,048 bound from the encoder excludes the local overcount and prompt-limit rejection branches. The real generation call at `0xb0b8e0` receives the token pointer and count. The generic public chat ABI can choose a smaller policy limit. |

The native allocation path requests a 32,768-byte template, 524,288 bytes for 131,072 scratch words, 131,072 normalized bytes and 8,192 bytes for 2,048 token words. The checker follows the allocator return pointers into the producer's actual slice descriptors. The decoder copy before the final descriptor stores moves 69,712 bytes from `SP+0x21458` to `SP+0x10368`. Replaying all 10,909 executed instructions of the linked `memcpy` checks each arbitrary source byte against the corresponding destination byte, the full read and write bounds, and the caller bank. Mutations shrink the scratch allocation, pass the wrong normalized buffer and substitute an incorrect copy pair. [Workspace paths](encoder_workspace.py) · [Copy replay](encoder_workspace_copy.py)

The source proof folds the observed candidate comparison, byte lookahead, piece selection and BPE returns over the remaining prompt. Each step either reduces the unconsumed input or returns a concrete error. The proof includes errors after any successful prefix. Its top-level theorem proves that the machine bounds-trap case is unreachable for valid input and that every successful count fits the caller's capacity. The formatter theorem instantiates either public template shape. The admitted normal service request has no system message and permits up to 16,384 user bytes, giving a template of at most 16,453 bytes. The public chat ABI also supports a borrowed, valid system string under its shared input-byte and template limits. [Formatter and UTF-8 proof](CHAT-INPUT.md) · [NFC](NFC.md) · [Pieces](PIECE.md) · [BPE](BPE.md)

The machine evidence uses the project's AArch64 semantics, Capstone, Z3 and exact ELF bytes. Verus checks the inductive source connection with the audited tokenizer standard-library shim. The result assumes ordinary AArch64 execution, mapped and disjoint nonwrapping ranges, read-only model tables, successful workspace allocations with their declared alignment and a normally returning session constructor. The scope ends on the dispatch to generation or the caller's public error path. Model inference, operating-system memory isolation and correspondence with a deployed release require their own evidence.

## Independent runtime comparison

Each image runs the unmodified native chat and tokenization functions on QEMU `max` and `cortex-a53`. For 14 inputs per profile, an external Hugging Face `tokenizers==0.21.4` oracle uses the exact `tokenizer.json` SHA-256 in the model manifest. The debugger observes the actual formatted UTF-8, every token slot, the result, three dirty-buffer sentinel sets and the succeeding dispatch. Cases cover optional system text, added tokens, Unicode normalization, contractions, embedded NUL, the maximum request and 2,047, 2,048 and 2,049 reference tokens. The harness stops at the original generation entry or the native tokenizer-error path. [Runtime comparison](encoder_result_vectors.py) · [Model manifest](../../models/tokenizer/manifest.json)

## Reproduction

Run the first two commands with each selected ELF. Supply the pinned Qwen3-0.6B `tokenizer.json` for revision `c1899de289a04d12100db370d81485cdf75e47ca`. The checked SHA-256 is `aeb13307a71acd8fe81861d94ad54ab689df773318809eed3cbe794b4492dae4`.

```sh
python3 proof/model-decoder/check_encoder_result.py "$ELF" --solver "$Z3"
python3 proof/model-decoder/encoder_result_vectors.py "$ELF" "$TOKENIZER_JSON" --clang "$CLANG" --lld "$LLD" --qemu "$QEMU"
python3 proof/model-decoder/check_encoder_result_fold.py --verus "$VERUS"
```

The receipt records the source and tool identities, both native and runtime report hashes and the complete strict Verus run of 202 verified judgments with zero errors. Three source mutations check remaining capacity, BPE error propagation and failure after a partial prefix.
