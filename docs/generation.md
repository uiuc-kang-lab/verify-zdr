# Greedy generation contract

`generation::generate` is available with the `decoder` feature. It runs a fresh
single-sequence request from prompt token IDs, using the pinned Qwen3-0.6B
decoder. The implementation uses no allocator, filesystem, network, or unsafe
Rust. It wraps `generation::generate_checked`, whose actual executable loop is
verified under the native arithmetic premise. The wrapper adds tested cleanup
on Rust unwinding; the proof covers ordinary returns. The production service
uses the checked path through the checked text composition.

```rust,ignore
let completion = confined_inference::generation::generate(
    &mut decoder,
    prompt_ids,
    output_ids,
    logits,
    confined_inference::generation::Options { max_new_tokens: 64 },
    || cancellation_requested(),
)?;
let generated_ids = &output_ids[..completion.generated];
```

The caller supplies immutable prompt IDs, mutable output token storage, and a
mutable logits buffer of exactly `qwen3::VOCAB` floats. The decoder separately
borrows caller-owned immutable weights and mutable KV caches. These buffers must
remain inside the intended privacy boundary. The function accepts only the
concrete decoder; the mockable backend interface used by unit tests is private.

## Limits and stopping

- The prompt must be nonempty and fit within the decoder's configured capacity,
  which is at most 2,048 tokens. Every prompt token must be in the vocabulary.
- Prompt length plus returned output length never exceeds that capacity. A
  prompt that fills the context produces a successful `ContextLimit` stop with
  zero output and no forward pass.
- The output buffer must have room for `max_new_tokens`. A smaller buffer is an
  error, even if the context or EOS would stop sooner.
- A zero generation limit produces `OutputLimit` with zero output and no
  forward pass, after validating the request and checking cancellation.
- Selection is greedy. Equal scores, including signed zeros, choose the lowest
  token ID. A NaN or infinity anywhere in the selected logit vector is an error.
- Generated EOS IDs `151643` and `151645` stop generation and are included in the
  output prefix and generated count. EOS IDs inside the prompt do not stop it.
- Stop priority after selection is EOS, then output limit, then context limit.
  The last returned token need not be fed back into the cache.

The API contains no chat-template or thinking-mode switch. The text adapter must
apply the pinned non-thinking chat template before calling it; raw token callers
are responsible for their own prompt formatting.

## Cancellation and cleanup

The cancellation callback is polled once after validation, before each forward
pass, and before each token selection. A single forward pass cannot be
interrupted. Cancellation discards all partial output and returns
`Ok(Completion { generated: 0, stop_reason: Cancelled })`.

Each request clears decoder state, logits, and output before use. At every normal
return, including validation and decoder errors, the entire logits buffer and
decoder KV/scratch storage are cleared. Success retains only the generated
output prefix; its unused tail remains zero. Errors and cancellation clear the
entire output. A drop guard also performs this cleanup during Rust stack
unwinding, including a panic in the cancellation callback. `panic = "abort"`,
process termination, and hardware failures do not run this cleanup.

For successful runs, `generation_verified::success_unique` establishes the same
generated prefix for equal prompt, model and public limits, regardless of old
cache/output/logit contents. Arbitrary cancellation decisions can suppress
success; callback side effects and equal completion status across differing
cancellation decisions are not proved. See [service composition](service-composition.md).

The prompt is an immutable borrow and is not cleared. The caller owns its
lifecycle, along with the retained output, text-tokenization storage, and any
transport copies. These fills establish logical buffer contents only; they do
not establish physical erasure of compiler copies, registers, or memory.

## Proof and tests

`scripts/verify.sh` includes the production generation path with `--no-cheating`.
`scripts/check-generation-proofs.py` requires actual proof failures for mutated
generation decisions. The algorithmic model fixes greedy choice and stopping
behavior; it does not establish model quality or a compiler correctness theorem.

Unit tests use a private mock backend to exercise independent feedback of
generated tokens, both EOS IDs, prompt/context boundaries, all validation
errors, output tails, nonfinite scores, decoder failure after partial output,
cancellation at every poll site, panic unwinding, and repeated requests. Model
reference tests separately exercise the actual decoder and greedy API against
the pinned reference implementation.
