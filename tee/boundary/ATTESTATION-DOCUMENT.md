# Checked Nitro signed document and signature input

`src/attestation_document.rs` is compiled into the production Nitro verifier.
`nitro/src/verify.rs` calls `parse` on the original COSE payload and calls
`signature_structure` with the original protected-header and payload slices.
The native verifier no longer uses serde to decode this signed document or to
construct its signature input. Serde remains a test oracle; the NSM driver has
its own separate CBOR dependency.

## Checked contract

The source contributes 56 verified executable/proof obligations with the pinned
Verus toolchain. No application `assume`, `external_body`, or unsafe operation
is used. `decode` is sound and complete for the declarative `document` grammar:
it succeeds exactly when some grammar derivation consumes the whole input.
The grammar is expressed separately from the executable decoder. This is
completeness for the explicitly supported profile below, not all of CBOR or
all encodings previously tolerated by serde.

The parser checks unsigned length decoding without overflow; every span remains
within its input. It preserves the exact original bytes rather than decoding
and re-encoding the signed payload. It accepts arbitrary field and PCR order,
rejects unknown and duplicate field names, rejects duplicate PCR indices, and
requires every mandatory field. UTF-8 checking rejects overlong sequences,
surrogates, truncated sequences, invalid continuation bytes and scalars above
U+10FFFF.

`claims` proves that the timestamp, leaf certificate, certificate bundle,
PCR0–PCR2 and report data originate in the corresponding typed document fields.
PCR selection uses the numerical index, not map order. `materialize` proves
that copied arrays and borrowed certificate slices equal those original spans.
The production entry point `parse` composes decoding, claim selection and
materialization without requiring a native caller to discharge a precondition.
Its `ParsedClaims` result is structurally validated data; authentication occurs
later in the [checked certificate and acceptance path](ATTESTATION-ACCEPTANCE.md),
using the native hash and P384/ECDSA primitives.

`signature_structure` proves its result is exactly the canonical CBOR array
`["Signature1", bstr(protected), bstr(empty), bstr(payload)]`. The protected and
payload contents are unchanged, including any supported nonminimal integer or
length encodings inside them. The output has at most `MAX_DOCUMENT + 21` bytes.
It succeeds for every four-byte protected header and payload of at most
`MAX_DOCUMENT` bytes; the outer checked parser separately establishes the
supported protected algorithm bytes.

## Supported signed payload profile

The signed payload is a CBOR map of at most 16 KiB with exact text keys.
A definite-length map contains 7–9 fields. The complete nine-field form can
also use the break-terminated map emitted by Nitro (`0xbf` through `0xff`).
Both encodings require exactly one of every mandatory field.

| Field | Accepted value |
| --- | --- |
| `module_id` | Definite text, strict UTF-8, 1–256 bytes |
| `timestamp` | Unsigned integer in 1–`u64::MAX`; checked freshness is applied separately |
| `digest` | Text exactly `SHA384` |
| `pcrs` | Definite map of 3–32 unique unsigned indices in 0–31, each a 48-byte byte string; indices 0, 1, 2 required and nonzero |
| `certificate` | Definite byte string of 1–1024 bytes |
| `cabundle` | Definite array of 1–16 definite byte strings, each 1–1024 bytes |
| `user_data` | Definite byte string of exactly 32 bytes |
| `nonce`, `public_key` | Either omitted or the single-byte CBOR null `0xf6` |

All definite unsigned-integer and length argument widths (immediate, 1, 2, 4,
8 bytes) are supported, including nonminimal widths. Negative integers, floats,
extra tags, non-text keys, integer arrays standing in for byte strings, unknown
fields and trailing bytes are rejected. The break-terminated payload map
requires both optional fields with the single-byte null value. Its final
break must immediately follow the ninth field and exhaust the signed payload.
The COSE envelope and all nested containers and strings use definite lengths.
Signature verification covers the original payload bytes, including the
opening map byte and any final break.

The executable code allocates only bounded metadata collections: at most nine
field entries, 32 PCR entries, 16 certificate spans, and a second list of at
most 16 borrowed certificate slices. It copies only the three 48-byte PCRs and
32-byte report data into claims. Input byte strings are borrowed. The signing
encoder allocates its bounded output. Collection logical-length and indexing
properties are checked; allocator capacity policy, allocation failure and
physical memory/stack behavior remain runtime assumptions.

## Validation and limits

`tests/attestation_document.rs` exercises original borrowed spans, claim ordering,
all definite length widths, full-width timestamps, missing/null optionals,
duplicate fields/PCRs, unknown fields, every truncation of a valid payload,
trailing data, container bounds, strict UTF-8, type distinctions and signature
header length transitions. Nitro's signed verifier fixtures continue
to exercise the production parser, encoder, PKI and signature verification.
`nitro/tests/attestation_profile.rs` compares signature bytes with independent
serde encoding and documents the definite/indefinite compatibility boundary.

`check-attestation-document-proofs.py` checks a baseline snapshot and 26 semantic
mutations, covering permissive parsing, wrong lengths/types/UTF-8, duplicates,
missing PCRs, altered claim mapping, changed signature context/header/payload,
and decoders/encoders that reject every valid input. Only an actual failed proof
obligation counts as a rejected mutation; compilation errors, solver exhaustion
and timeouts fail the regression runner.

This discharges the application signed-payload CBOR and signature-serialization
obligations for this profile. The separate
[certificate and acceptance proof](ATTESTATION-ACCEPTANCE.md) checks the
restricted DER/path policy and composes original claims with signature checks.
Native SHA/P384/ECDSA implementations, trust-root provenance, wrapper effects,
Rust/LLVM correctness, allocator behavior, AWS hardware and OS behavior remain
separate obligations. An arbitrary `ParsedClaims` value is not authenticated
evidence; only the checked acceptance path constructs its accepted witness.
