# Request storage and memory isolation

The inference library uses these verified storage components in the actual
Qwen decoder and generation path. This document describes their contracts and
how they compose with the checked decoder, text request and TEE service. The
current service-level claims and assumptions are in the
[confidentiality inventory](docs/observable-confidentiality.md).

## Contracts

- `layout::plan` calculates adjacent cache, output, and scratch ranges in u32
  words and their byte count. It succeeds exactly when the mathematical total
  fits the supplied byte budget. All products and sums are checked. The budget
  excludes weights, stack, compiler temporaries, code, and platform overhead;
  it is not a whole-process or enclave memory estimate.
- `session::Session` exclusively borrows a caller-owned word slice. Construction
  starts inactive. `begin` starts or restarts a request with an empty readable
  prefix. It does not erase old backing words.
- `append` and `append_record` extend a ghost sequence recording exactly the
  words written since the latest `begin`. The verified invariant connects that
  sequence to the initialized backing prefix. `read` succeeds exactly for an
  active session and an index inside that prefix, and returns the corresponding
  current-request word. `initialized_range` lends only an immutable initialized
  subrange; no accessor exposes the unused backing capacity.
- `cache::KvCache` appends fixed-width records. A record can hold all K/V words
  for a decode position, in a caller-chosen order. Zero width is rejected;
  malformed or oversized appends leave the initialized history unchanged.
  Reads check position, channel, initialization, and address arithmetic.
- `finish` makes the object inactive and logically zeros its entire backing
  slice, including unused capacity. Use it on both completion and rejection.
- `layered_cache::LayeredCache` composes `KvCache` into records ordered by token,
  then layer. Its constructor checks positive dimensions and the exact backing
  length with overflow checks. Append accepts only the next layer, advances the
  token position after the last layer, and rejects incomplete or excess records.
  Reads validate layer, position, channel and current-request initialization.
  `record` validates once and lends the complete initialized record with a
  lifetime tied to the cache borrow. Rust excludes mutation/reset while used.
- `qwen3::workspace_plan` checks the supported context/output limits and delegates
  to the verified budget planner. The host adapters use its disjoint cache and
  generated-token ranges in one u32 allocation.

The storage method proof preconditions express representation invariants.
Constructors establish these invariants, every method preserves them, and
private fields prevent safe callers from forging invalid states. These storage
modules use safe, allocation-free Rust. Ghost history is erased in executable
builds; compiler behavior and Rust ownership remain assumptions.

## Lifecycle and integration obligations

The intended sequence is `new -> begin -> append/read -> finish`. Calling
`begin` again invalidates the previous readable prefix even without a preceding
wipe. Append errors are recoverable and do not automatically finish a request.
The request owner must call `finish` for every owned buffer on both success and
rejection. There is no automatic cleanup on `Drop`, panic, abort, or process
termination. Dropping the object returns access to the original caller-owned
slice; that caller can inspect unwiped words if it omitted `finish`.

The cache stores u32 words, preserving arbitrary f32 bit patterns. It makes no
claim about the provenance or numerical correctness of words supplied by the
caller. The decoder now packs each layer's K then V values into a complete
record and accesses them only through `LayeredCache`. Its position comes from
the cache's checked state. Reset delegates to a verified helper that invokes
`finish` and `begin` and bit-zeroes all ten activation buffers; Drop invokes
reset. A storage error resets decoder state and clears logits. Direct `step`
validation errors preserve state, as documented; request owners should use the
higher-level generation/text wrappers for all-return cleanup.

The checked generation path writes selected IDs directly into its output slice,
with a verified current-request prefix and zero-tail invariant. Entry clears the
full output. Success deliberately releases the generated prefix to the caller;
errors and cancellation clear the output, and the compatibility wrapper also
clears it on unwind. Text generation clears that token buffer after decoding and
releases only response bytes. The checked inner generation/text functions prove their
ordinary-return cleanup; the compatibility wrappers add tested unwind guards.
Native f32 operations retain the explicit arithmetic premise. See
[docs/request-contract.md](docs/request-contract.md) for the accepted boundary.

The ghost-history invariant proves current-request provenance for storage
reads, independently of old backing contents. By itself it does not prove
relational noninterference of floating-point inference, equal timings, physical
erasure, or absence of external persistence by a runtime or caller. The additional
`request_isolation` proofs compare the actual storage operations under the same
command/write trace, including scoped record views. They do not prove that the
transformer produces that same trace. Separate decoder, generation, tokenizer,
text and concrete-producer proofs now establish successful current-request
content independence; the producer also proves whole-response equality when
status agrees. See [service composition](docs/service-composition.md) for these
stronger conditional results and [scoped views](docs/cache-views.md) for the
storage boundary and historical real-model tests.

## Validation

Run the standard scripts from this repository:

```sh
./scripts/verify.sh --triggers-mode silent
./scripts/test.sh
./scripts/check-proof-regressions.sh
```

The layer-aware suite has eight tests, including 6,000 seeded randomized
operations checked against current-request histories and record views. Borrow
compile-fail checks cover the three view APIs; proof mutations cover stale views,
incorrect record mapping, omitted cleanup, unequal paired writes, and budget
underallocation. The full numerical/reference
suites should be rerun after changing cache layout. These finite tests remain
host checks, distinct from the conditional source proofs and Nitro acceptance.

## Integration history

The original storage integration was based on commit `97d4a27` and transferred
only the component contracts. Subsequent changes added checked transformer,
request and service composition. Historical receipts document the source they
tested; they do not automatically validate the current checkout.
