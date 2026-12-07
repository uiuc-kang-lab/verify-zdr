# Standard-library boundary for tokenizer proofs

This proof-only crate supplies a missing Verus contract for Rust's existing safe
UTF-8 conversion. It contains assumptions about the standard library, not a
verified implementation of UTF-8 conversion. The executable tokenizer,
normalizer, byte-pair merging, formatter, and decoder remain subject to
`--no-cheating` verification.

The additional trusted declarations are deliberately narrow:

| Declaration | Assumed property |
| --- | --- |
| `core::str::from_utf8` | Success returns a string with exactly the input bytes, which satisfy `vstd::utf8::valid_utf8`; failure means the input bytes do not satisfy that predicate. |
| `ExUtf8Error(core::str::Utf8Error)` | An opaque declaration of the standard-library error type, whose fields are private. No error payload is inspected by the tokenizer wrapper. |

The error-type declaration needs `external_type_specification` and
`external_body` to hide its private representation. That annotation does not
hide an executable tokenizer function. The behavioral declaration is the named
`assume_specification` for `core::str::from_utf8`. The checked wrapper in
`src/tokenizer_utf8.rs` maps its error to `TokenizerError::InvalidToken`.

Existing Verus/vstd specifications, Rust reference validity, the compiler, and
the execution environment remain part of the wider trust boundary. This crate
adds no assumption about Unicode normalization correctness, BPE, table validity,
token selection, output cleanup, model identity, or inference behavior. In
particular, it does not establish equivalence to a reference tokenizer.

## Verification workflow

From the repository root, with the pinned environment loaded:

```bash
source scripts/env.sh
scripts/verify-stdlib.sh target/tokenizer-proof
```

This exports `std.vir` and compiles `libtokenizer_std_specs.rlib`. A result of
`0 verified, 0 errors` for this crate records successful processing of the
premises; it does not mean those premises have been proved. The actual
implementation checks retain `--no-cheating` and import the boundary:

```text
--no-cheating
--import tokenizer_std_specs=target/tokenizer-proof/std.vir
--extern tokenizer_std_specs=target/tokenizer-proof/libtokenizer_std_specs.rlib
```

The dependency is enabled only under `cfg(verus_keep_ghost)`. Ordinary production
builds call `core::str::from_utf8` directly and do not link this proof crate.
The main verifier scripts arrange the export/import steps. The premise source,
compiler version, and imported proof artifact belong in the release evidence;
changes to the declaration source change the trusted assumptions and require
corresponding review and documentation.

Removing this premise requires checking the relevant UTF-8 implementation and
its connection to the library operation used in the final artifact; merely
moving the declaration does not discharge it. See the
[stronger formal assurance plan](../../docs/formal-assurance-plan.md).
