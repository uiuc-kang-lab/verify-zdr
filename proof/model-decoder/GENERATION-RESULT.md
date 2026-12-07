# Greedy generation on the selected ARM64 service

On the recorded original and framed service executables, a successful uncancelled call to the BF16 token generator returns the greedy sequence specified by `generation_verified::sequence` for the mapped weights and validated prompt. For capacities 1 through 2,048 the proof also determines the public result on cancellation, ties and early limits. The numerical claim is equality with the production binary32 model, under its stated floating-point and memory assumptions. [Production specification](../../src/generation_verified.rs) · [Checked inputs and observations](generation-result-evidence.json)

| Path through the generator | What the original caller receives |
| --- | --- |
| Invalid request | The first applicable error in this order is empty prompt (5), prompt beyond capacity (6), invalid token (7), short output (8), or wrong logits length (9). Output is zero. |
| Initial poll reports cancellation | Zero generated tokens, stop code 3 and zero output, including when the budget is zero or the prompt fills the context. |
| No budget, or no context room | Zero generated tokens. A zero budget gives output limit (1). Otherwise a full prompt gives context limit (2). |
| A selection sees a NaN or infinity | Error 10 and zero output, including any earlier emitted tokens. |
| A poll reports cancellation during prefill or between selections | Zero generated tokens, stop code 3 and zero output, including any earlier emitted tokens. |
| Successful emission | The returned prefix contains the smallest vocabulary index with a maximal finite logit at each step. The two EOS IDs give stop code 0. Otherwise reaching the output budget gives 1, then reaching the context limit gives 2. The count includes the last selected token. All unused output words are zero. |

Every ordinary return clears the provided logits, live K/V allocation and decoder activation storage, resets the decoder counters, and restores the caller's stack and saved register bank. Cleanup on these two binaries preserves the 8,168-byte interval below the stack that held the last layer's K/V on a completed original decoder call. A separate direct-publication executable changes that stack behavior and has its own qualification. [Native cleanup](GENERATION-CLEANUP.md) · [Stack observations](KV-LIFETIME.md) · [Alternative executable](../../experiments/direct-kv/NATIVE.md)

## From physical calls to returned words

The first native pass validates every prompt token. Prefill feeds those tokens in order to the full 28-layer decoder. The selector reads the final prompt call's 151,936 logit words. Each continuation feeds the token just published to the decoder, consumes that call's logits for the next selection, and advances one output word. The final emitted token needs no further decoder call. The continuation measure is the smaller of budget and remaining context, minus the current output index. The checked back edge reduces it by one. [Prefill](GENERATION-PREFILL.md) · [Native decoder history](DECODER-STEP.md) · [Token selection](FIRST-MAX.md) · [Emission](GENERATION-EMISSION.md) · [Selector loop and rank](GENERATION-LOOP.md)

Four Verus lemmas connect these observations to the public result. They identify the greedy prefix at every emission, derive the caller's entire output from the initial clear and successive one-word stores, establish the source authorization predicate on the actual output and returned completion, and establish the exact stop reason on an empty completion. Strict verification of the assembled decoder crate checked 291 items with zero errors. Six semantic mutations failed their proof obligations, including reusing old scores, overwriting the first output slot, returning a nonzero output tail, and losing cancellation when the budget is zero. The native checks also cover the error records, zeroing paths and return ABI. Independently resampled poll status and event words allow cancellation to become visible after a successful decoder call. [Source lemmas](generation_replay.rs) · [Native composition](check_native_generation.py)

## Full-checkpoint executions

An independent binary32 implementation read the 1,192,099,840-byte checkpoint and starting token 17. It selected 14,582, then 25, then 576. The QEMU harness entered the real constructor once and the real generation entry 11 times on the same capacity-four decoder in each of four runs. Both service images ran with the `max` and `cortex-a53` CPU profiles. The actual return record, output words and guard words matched in all 44 calls. Each return also had zero in all 229,376 cache words, all 17,408 activation words, and the complete supplied logit slice. The runs exercised successive predictions, a budget/context tie, a two-token prompt, cancellation before a zero budget, and all five validation exits. Source induction and symbolic machine checks cover the remaining histories and stop cases. [Independent reference](decoder_step_reference.py) · [Case checks](generate_checkpoint.py) · [Native entry harness](generate_checkpoint.S)

## Handoff to public text

The chat caller passes this exact returned token prefix to the production tokenizer with special-token skipping and the smaller of the caller's byte limit and available output bytes. The model has 151,936 output IDs. The tokenizer accepts IDs below 151,669. A selected ID in the remaining range can therefore produce a tokenizer error and a cleared byte response even when token generation succeeds. [Native text result, errors and cleanup](TEXT-DECODE.md)

## Assumptions and replay

Run the two native checkers once per service ELF. Their replay uses the [decoder numerical dependencies](SOFTMAX.md). The full-checkpoint comparison also uses NumPy and both executable images.

The proof uses the repository's scoped ARM64 instruction interpreters and their interpretation of memory, register and decoder observations in Verus. It assumes ordinary ABI returns, a valid initialized BF16 decoder, immutable mapped weights and prompt, legal nonwrapping and separated allocations, and the checked floating-point environment. Poll may report any signed status and event bits within the checked ABI. The OS must return control for this normal-return claim. Native zero fill requires the stated DCZID and DC ZVA behavior. Process abort, physical remanence outside the documented live buffers, text tokenization, transport, hardware attestation and operator release approval have separate obligations. [Machine assumptions](DECODER-STEP.md) · [Prefill and polling](GENERATION-PREFILL.md) · [Application proof status](../../assurance/APPLICATION-PROOF.md)

```sh
source scripts/env.sh
python3 proof/model-decoder/check_decoder_composition.py /path/to/nitro-service --verus "$ZDR_VERUS"
python3 proof/model-decoder/check_native_generation.py /path/to/nitro-service --verus "$ZDR_VERUS"
python3 proof/model-decoder/check_generation_replay.py --verus "$ZDR_VERUS" --controls
python3 proof/model-decoder/generate_checkpoint.py /path/to/weights.bf16 /path/to/original /path/to/framed \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
