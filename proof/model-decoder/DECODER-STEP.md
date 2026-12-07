# One successful native BF16 decoder step

On the original and framed ARM64 service executables, a normal call to `Decoder::step` returns the 151,936 public binary32 logit words specified by `decoder_model::logits`. It appends exactly 57,344 K/V words, leaves every earlier raw cache word intact, advances the position once and returns with pending layer zero. The input is a valid BF16 decoder at a position below its capacity, a token below 151,936, and a caller-owned output array of the required length. The result covers positions 0 through 2,047 under the selected floating-point environment, immutable code and weights, separated mapped allocations, valid cache history and ordinary ABI control flow. [Production contract](../../src/decoder.rs) · [Machine component checker](check_decoder_composition.py) · [Verifier induction](decoder_composition.rs)

The checker starts from the linked embedding and its five stock HOL Light judgments. It replays the numerical layer prefix, both K/V publication paths, the attention and feed-forward suffix, and the final normalization, projection and public return on each ELF. For each layer it matches the physical matrix offsets, persistent stack slots and successor address. Layers 0 through 26 return to the same header. Layer 27 transfers to the terminal normalization path, which restores the caller's stack pointer and registers X19 through X30. [Embedding](EMBEDDING.md) · [Layer prefix](LAYER-ENTRY.md) · [Layer suffix](LAYER-OUTPUT.md) · [Public return](TERMINAL-LOGITS.md)

The source proof takes raw hidden, K/V, attention and logit observations at those boundaries. Each cache publication appends the raw key bits followed by the raw value bits. The proof applies the production cache-packing lemmas to obtain the canonical cache used by the numerical model. It carries raw prefix equality separately, so earlier NaN payloads are preserved. Intermediate floating values are compared after NaN canonicalization. The final machine loop canonicalizes NaNs before the caller observes the output. Its raw bits match the source, including both signed zeros. The induction measures 28 transitions between 29 headers and invokes the production `layers` and `logits` definitions directly. [Induction runner and negative controls](check_decoder_induction.py) · [Production cache observations](../../src/decoder_cache.rs)

For consecutive successful calls starting with an empty cache, the result at every nonempty prefix equals the production generation model's `replay` on that prefix. This holds for any valid sequence of up to 2,048 tokens within the configured capacity. The proof uses the previous call's raw cache as the next input and shows that every earlier raw word survives through any later successful return. It places no constraint on the caller's initial logits before the first success. The strict decoder-enabled crate verified 287 obligations. Substituting the first token, discarding cache history or returning stale logits each broke the theorem. [History induction](decoder_sequence.rs) · [Checked results](decoder-sequence-evidence.json)

The machine contracts use project-specific AArch64 instruction interpreters, exact byte bindings, SMT and floating-point checks. The interpretation of their cut results connects those checkers to the predicates in the Verus theorem. A single proof in stock AArch64 semantics for the entire instruction stream remains open. This numerical result also leaves separate obligations for memory erasure, loader and platform behavior, the encrypted application and operator approval. In particular, the selected images retain bytes of the final K/V record on the released decoder stack. [Physical stack evidence](KV-LIFETIME.md) · [Application proof obligations](../../assurance/APPLICATION-PROOF.md)

The runtime fixture calls the original constructor and makes three calls on the same cache with capacity two. Tokens 17 and 151,935 each succeed. A third valid token returns the context-full error. On both CPU profiles of both images, it compares all written cache words and all logits after each call to a calculation from only the checkpoint weights and public token IDs. Across the four runs it compares 2,970,112 words and checks the position, pending layer and used length at each return. [Reference calculation](decoder_step_reference.py) · [Native caller](decoder_two_steps.S) · [Recorded evidence](decoder-composition-evidence.json)

```sh
source scripts/env.sh
python3 proof/model-decoder/check_decoder_induction.py --controls
python3 proof/model-decoder/check_decoder_sequence.py --controls
python3 proof/model-decoder/check_decoder_composition.py /path/to/original-service
python3 proof/model-decoder/check_decoder_composition.py /path/to/framed-service
OPENBLAS_NUM_THREADS=1 python3 proof/model-decoder/decoder_step_vectors.py \
  /path/to/weights.bf16 /path/to/original-service /path/to/framed-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```

The native numerical checkers require the dependencies documented for the [softmax proof](SOFTMAX.md). The independent checkpoint calculation also uses NumPy.
