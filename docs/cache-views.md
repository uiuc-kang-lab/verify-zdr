# Scoped cache views and request isolation

Qwen attention now calls `LayeredCache::record(layer, position)` once per
record/head/pass and traverses its returned immutable slice. This replaces a
checked cache call for each individual K/V scalar. The token-major record layout
and FP32 arithmetic order are unchanged. Ordinary Rust slice bounds still apply.

## What the view proves

`Session::initialized_range(start, count)` proves that a successful view equals
exactly that subrange of the words written since the most recent `begin`. It
rejects inactive storage, an overflowing range, and any range extending past the
initialized prefix. `KvCache::record` and `LayeredCache::record` compose this
contract with checked record/layer coordinates and return only complete records.
Unused backing capacity is never exposed.

The returned lifetime belongs to the immutable borrow of the cache, not its
longer-lived backing allocation. Safe Rust therefore prevents append, reset,
finish, backing reuse, or owner destruction while the view remains in use.
`scripts/check-cache-borrows.py` checks a compiling/running positive control and
21 negative fixtures against the expected compiler error and source line.
Verus checks the contents/provenance contracts; the Rust compiler checks these
borrowing restrictions. Neither uses a new unsafe operation or trusted axiom.

## Additional proved isolation components

The production `Decoder::reset` delegates its cache and all ten activation
buffers to `request_isolation::reset_decoder_state`. That executable helper is
verified to clear the entire cache, restart an empty active history at position
zero, and set every supplied activation's bits to zero without changing lengths.
The checked `Decoder::reset` supplies those fields and preserves the decoder
invariant. Its ordinary Rust `Drop` invocation remains outside the source
theorem. These are logical memory writes, not physical-erasure guarantees.

`request_isolation::replay_sessions` executes the real storage operations twice.
The prior histories and backing words may differ arbitrarily; capacities must
match. After beginning both requests, any identical finite sequence of
begin/append/read/finish commands produces equal success/rejection observations
and read values, with both complete backing stores zero on return. It normalizes
all storage error variants to rejection, as the decoder maps them to one cache
error. It does not assert equality of the individual `SessionError` variants.

The paired `LayeredCache` helpers prove a corresponding composition: restarting
unrelated old histories establishes the relation; equal current record appends
preserve it; reads and scoped views agree; finish revokes and clears both.
The relation equates current-request records and public geometry, without
equating unused backing contents. Appended words may be private.

These are conditional storage noninterference proofs. **Identical commands and
appended values are a premise of these storage lemmas.** Separate proofs now
check the actual tokenizer, generation, decoder and text control flow and connect
successful results to unique current-input models. The concrete service producer
also proves equal full response records for the same current request, model,
public capacities and status. See [service composition](service-composition.md)
and the [confidentiality inventory](observable-confidentiality.md).

The native arithmetic relationship remains an explicit environmental premise:
the pinned verifier's primitive float relations alone do not establish it.
Production `exp`/`sqrt` use checked deterministic algorithms, and RoPE uses fixed
tables; production inference no longer calls `libm`. Their refinement proofs do
not prove approximation accuracy or compiler/hardware correctness. See
[native arithmetic](native-arithmetic-integration.md).

## Runtime validation

`scripts/check-qwen-isolation.py` runs the actual Qwen model through bounded text
inference. Nine histories compare response bytes, completion/status and
cancellation-poll counts against a fresh request: two poisoned initial caches,
a live raw-decoder prefix, a previous successful response, input/output rejection,
and entry/prefill/partial-output cancellation. The checks also inspect cleared
scratch and response tails after every text call and the complete cache after
decoder destruction. These are finite tests, not exhaustive noninterference.

Both `scripts/check-inference.sh` and the native Linux runner include the borrow
gate and real-model history test. The full-logit, autonomous generation,
2,048-token context, and embedded text comparisons remain numerical regression
gates against the pinned Transformers reference.

The historical [recorded performance comparison](../validation/cache-view-performance.json)
runs all 2,048 input tokens before and after the change. All vocabulary entries
at ten sampled positions are bit-identical. The scalar-cache process took
270.99 seconds and the scoped-view process 258.18 seconds (about 4.7% less wall
time and 8.0% less user CPU time). This is one sequential desktop pair, with no
confidence interval or TEE timing claim.

## Platform boundary

The views and reset helper remain allocation-free safe `no_std` Rust. Historical
native Linux AArch64 validation covers the proofs, tests, model/reference checks,
and embedded executable at commit `5873bd8`, under Ubuntu 24.04 with 4 KiB pages.
The final ELF gate verifies that the exact weight bytes occupy read-only,
non-executable load segments. Linux x86-64 remains cross-build only; different
ARM64 page sizes and other targets need their own execution checks. See
[the native Linux evidence and reproduction instructions](linux-validation.md).

The [Nitro service](../tee/nitro/README.md) now implements attested key binding,
encrypted requests/replies and a one-shot lifecycle. The local proofs and host
tests do not establish actual enclave execution; Nitro acceptance remains
separate. The stdin/stdout executable is a public-fixture host adapter.
Timing/access patterns, response lengths and physical erasure retain the
exclusions in the [request contract](request-contract.md).
