# Tokenizer verification scope

The production Qwen tokenizer is checked as executable Rust, including table
access, Unicode decomposition/composition/reordering, pretokenization, byte-pair
merging, special-token recognition, chat formatting, and incremental byte
decoding. `src/tokenizer.rs` reexports the public entries from the checked
modules. The historical standalone tokenizer receipt
[`validation/tokenizer-proof.json`](../validation/tokenizer-proof.json) reports
**131 verified, 0 errors** with `--no-cheating` and the explicit standard-library
import below. Counts apply to that receipt's source hashes; current full-service
totals belong to the candidate release receipt.

## What the contracts establish

`format_chat`, `encode`, and `decode` each refine an exact algorithmic model
whose inputs are the current request, fixed embedded tables, and public buffer
capacities. Every successful return identifies the exact output prefix and
clears its unused tail. Every error identifies the exact modeled error and
clears the entire output. `encode` also clears the caller's scratch and
normalized-text buffers on every ordinary return.

`src/tokenizer_isolation.rs` calls the actual public entries twice with arbitrary
different incoming buffer contents. Equal current inputs and equal capacities
produce equal results and equal complete output buffers. These harnesses are
proof-only; they are absent from ordinary builds.

Incremental `TextDecoder::push` deliberately depends on pending bytes from the
preceding chunk. Its exact state-transition contract is useful within one
request; request isolation requires `new` or `reset` at the start. The complete
`decode` entry creates fresh state. Lower-level `verified_bpe::bpe` and
`verified_normalization::normalize` do not promise to clear all caller scratch
or unused tails; `encode` supplies that lifecycle contract.

All clearing here is logical clearing in the Rust model. These contracts do not
establish physical erasure of registers or stack copies, execution of cleanup
after abort, timing or memory-access noninterference, or OS/platform behavior.

## Trust and semantic limits

The only additional standard-library behavior assumed by this integration is
`core::str::from_utf8`: successful conversion preserves the exact input bytes
and implies the modeled UTF-8 validity predicate; failure implies invalidity.
Its private error type is opaque. The declarations and their export/import
workflow are documented in [proof/stdlib](../proof/stdlib/README.md). Exporting
that premise crate is not proof of the standard-library implementation. The
tokenizer's own executable bodies remain under `--no-cheating`; ordinary builds
have no dependency on the proof-only premise crate.

Existing Verus/vstd specifications, Rust reference validity, and compiler and
hardware correctness remain assumptions. The models use the actual fixed table
constants and check bounds/schema conditions where required. No theorem of
equivalence to the upstream tokenizer, Unicode normalization specification, or
the table generator is assumed or claimed. Similarly, byte decoding refines its
explicit repair algorithm; equivalence to `String::from_utf8_lossy` and universal
validity of successful repaired output are supported by tests, rather than
separate completed formal theorems.

## Runtime and regression evidence

The implementation snapshot recorded in the receipts below passed 54 tests in
both debug and release builds,
including three new decoder tests: every two-byte input, 50,000 deterministic
arbitrary byte strings, and scalar boundaries/incomplete-prefix cleanup. The
pinned Hugging Face corpus matched exactly for 16,604 encodings, 6,564 decodings,
and 16 single-turn non-thinking chat templates. Coverage includes multilingual
text, canonical decompositions, combining-order interactions, special tokens,
whitespace, random Unicode, and malformed byte sequences. Padding vocabulary
IDs remain intentionally invalid in this runtime.

`scripts/check-tokenizer-proofs.py` snapshots the actual tokenizer, tables, and
standard-library premises. It first checks the unchanged source and then
requires semantic rejection of 18 executable mutations, covering stale output,
wrong token selection, merge tie order, changed normalization/category rules,
state retention, and missing cleanup. Syntax/compiler failures and timeouts do
not count as proof rejection. Its default receipt is under `target/`, so release
gates do not modify tracked evidence.

The encoder scans for the next added token once per plain-text span and then
consumes the span in a separate checked piece loop. This preserves the previous
scan strategy. The short-word benchmark covers 4,096 through 65,536 words and
compares identical outputs to the prior artifact. Shared-host timings include
process startup and the development protocol; they are not performance bounds.

From a prepared checkout:

```bash
source scripts/env.sh
python3 scripts/check-tokenizer-proofs.py
cargo test --offline --locked --features tokenizer
cargo test --offline --locked --release --features tokenizer
cargo build --offline --locked --release --features tokenizer --example tokenizer_check
.tools/reference/bin/python scripts/check-tokenizer.py
```

Historical receipts are `validation/tokenizer-proof.json`,
`validation/tokenizer-proof-reference.json`, `validation/tokenizer-proof-scaling.json`,
and `validation/tokenizer-proof-integration.json`. They record proof inputs,
test counts, reference results, and executable identity. A contemporaneous
source snapshot and binary hash are not an attested compiler-to-binary link.
