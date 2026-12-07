# Qwen3 text interface and tokenizer

The `tokenizer` feature provides safe, `no_std`, allocation-free text processing
for the checkpoint pinned in `models/qwen3-0.6b.json`. Enabling both `decoder` and
`tokenizer` also exposes `text::chat`: a bounded single-turn request with an
optional system message, a user message, and the Qwen non-thinking generation
prefix. Tools and multi-turn histories are not implemented by this interface.
The actual formatting, normalization, BPE and decoding bodies are checked
against explicit algorithmic models. The checked text composition uses those
contracts together with the verified decoder/generation path. This is separate
from proving equivalence to the upstream tokenizer or Unicode standard; see
[the exact verification scope](tokenizer-verification.md).

## Runtime data and memory bounds

The tokenizer embeds **4,080,053 bytes** of read-only tables (approximately
3.89 MiB). These tables hold the byte vocabulary, merge ranks, NFC decomposition
and composition mappings, combining classes, and Unicode letter/number/space
ranges. It does not parse JSON or access a filesystem at runtime. Binary table
integers are explicitly little-endian and read with safe byte operations; no
alignment assumptions or unsafe casts are involved.

Let `U` and `S` be the UTF-8 lengths of the user and optional system messages.
The exact formatted prompt size `T` is:

- Without a system message: `T = U + 69` bytes.
- With a system message, including an empty one: `T = U + S + 99` bytes.

Callers must check additions for overflow when calculating capacities. The text
wrapper simply accepts fixed caller-owned buffers and rejects insufficient
capacity; it never allocates or resizes them.

For a formatted prompt of `T` bytes, conservative successful tokenization
capacities are:

| Buffer | Capacity | Storage bytes |
|---|---:|---:|
| Formatted template | `T` bytes | `T` |
| Tokenizer scratch | `4*T` `u32` cells | `16*T` |
| NFC UTF-8 buffer | `4*T` bytes | `4*T` |
| Prompt token output | Up to `4*T` `u32` cells | Up to `16*T` |

`tokenizer::scratch_capacity(T)` computes `4*T` with overflow checking. Both
scratch buffers use that returned element count, with the different element
types above. Smaller buffers are valid when the actual normalization and BPE
results fit. In a 2,048-token deployment, set the prompt-token buffer to **2,048
cells** to impose that bound; the tokenizer returns `OutputTooSmall` if the
prompt cannot fit. Generation separately enforces its total context budget.

For the table above, transient tokenization storage is at most `37*T` bytes,
excluding input strings, tables, and the fixed local scalar variables. With a
2,048-cell token buffer instead, it is `21*T + 8,192` bytes. The decoder's cache,
scratch and logits are additional, independently bounded storage. For example,
a 16 KiB formatted-prompt allowance and 2,048 prompt slots consume 352,256 bytes
for these text buffers (344 KiB).

Generated-token capacity must accommodate `max_new_tokens`. Decoded output is a
separate caller-selected byte budget. The largest raw token spelling in this
checkpoint is 128 bytes. A conservative complete UTF-8 decoding capacity is
`384 * generated_token_count` bytes, allowing U+FFFD repair of each malformed
byte. Tighter budgets return `OutputTooSmall` and discard partial output rather
than silently truncating. The incremental `TextDecoder` retains at most three
pending UTF-8 bytes in a four-byte array. Its repair algorithm is intended to
produce valid UTF-8; exhaustive short-input and randomized tests support this,
while universal validity is not a separate completed formal theorem. Callers
must call `finish` at the end to flush an incomplete scalar.

BPE is quadratic in the longest pretokenized piece; canonical combining-mark
ordering is quadratic in the longest combining run. Allocation-free does not
mean constant time. Enforce a raw text byte limit as well as a token/context
limit for adversarial requests. These algorithms and vocabulary accesses are
not constant-time with respect to input content.

## Compatibility contract

`encode` performs the pinned NFC normalization, ordered regex pretokenization,
byte-level BPE, and added-token recognition. It does not implicitly insert BOS
or EOS. All literal added-token spellings, including `<|im_start|>` and
`<think>`, are recognized exactly like the reference. `format_chat` does not
escape them or establish trust separation between roles. A service that needs
to forbid control-token literals must implement that policy explicitly before
formatting; this tokenizer is not a prompt-injection defense.

`decode_bytes` concatenates raw token bytes. A single token may contain an
incomplete or malformed UTF-8 fragment. `decode` and `TextDecoder` repair invalid
sequences with U+FFFD, matching the reference on valid vocabulary IDs. With
`skip_special=true`, only IDs 151643 through 151656 are skipped. `<think>`,
`</think>` and the other non-special added tokens remain visible.

The model's output head has 151,936 slots, but the tokenizer has **151,669
entries**. IDs 151669 through 151935 are padding-only output slots. Rust decoding
returns `InvalidToken` for these IDs; the Python reference silently drops
unknown IDs. This deliberate failure mode prevents invisible loss of generated
output. The text wrapper propagates the error and clears its output.

## Buffer lifecycle

`encode` clears its entire normalization and scratch buffers on every return,
including errors. It clears token output on error and leaves the unused output
tail zero on success. The decode and formatting functions similarly clear
output on error. The text request guard clears its prompt, generated-token,
template, normalization, scratch and logits buffers on success, errors,
cancellation, or Rust unwinding; it also resets the decoder. Only successful
response text is retained. Immutable input strings remain caller-owned.

These are logical memory writes, not guarantees of physical erasure, protection
against compiler copies, or cleanup after abort/process termination. Release
builds use `panic=abort`; unwinding cleanup is tested in development builds only.

## Reproducible preparation and checks

After preparing the pinned checkpoint and reference Python environment:

```sh
.tools/reference/bin/python scripts/prepare-tokenizer.py
bash -c 'source scripts/env.sh; cargo build --offline --release --features tokenizer --example tokenizer_check'
.tools/reference/bin/python scripts/check-tokenizer.py
bash -c 'source scripts/env.sh; cargo test --offline --features decoder,tokenizer'
```

The generator requires `tokenizers==0.21.4`, verifies the tokenizer JSON SHA-256
against the checkpoint lock, and records every emitted table hash in
`models/tokenizer/manifest.json`. Unicode categories are extracted from the
reference's regex engine. Canonical decomposition/composition and combining
order are inferred from its normalization engine. The reference uses different
Unicode versions in some components, so substituting host Unicode categories
or normalizations would not preserve exact behavior. Python's `unicodedata`
provides candidate combining-class anchors only; each anchor is validated with
the reference before use. Re-running preparation produces identical table and
manifest hashes in the pinned environment.

The historical `validation/tokenizer-reference.json` records exact parity for **16,604 encoding
cases, 6,564 decoding cases, and 16 chat-template cases**. Coverage includes
multilingual text, Unicode blocks, canonical decompositions, combining reorder,
random Unicode strings, whitespace, added tokens, and malformed UTF-8. Seven
Rust tokenizer tests in that snapshot exercised bounded buffers, errors, and
incremental decoding; seven text-wrapper lifecycle tests used a private mock
seam to exercise cleanup without allocating model weights. Later proof and test
coverage is recorded in [tokenizer verification](tokenizer-verification.md) and
the candidate release receipt. These finite tests are not a proof of all Unicode
inputs.

All test inputs are public synthetic data. The host reference harness intentionally
prints mismatch inputs and writes a test report; it is not a production service.
The tables derive from the Apache-2.0 Qwen checkpoint; preserve its model license
when distributing an artifact that contains them.
