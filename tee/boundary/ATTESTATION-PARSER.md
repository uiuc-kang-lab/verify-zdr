# Checked attestation envelope parsing

The production Nitro verifier calls [`attestation_parser::decode`](src/attestation_parser.rs)
before decoding the signed document. The checked implementation borrows fields
directly from the evidence buffer. It does not allocate, recurse over attacker
containers, or construct a generic CBOR value tree.

## Established properties

`decode(bytes)` returns a value **if and only if** there is a `valid_layout` for
those bytes. The layout is a separate declarative grammar specifying:

- An input length from 1 through 16,384 bytes.
- An untagged array or exactly one CBOR tag 18 followed by the array.
- Exactly four array elements, in order: protected byte string, unprotected map,
  payload byte string, and signature byte string.
- Protected content exactly `a1 01 38 22` (the existing ES384-only profile) and an
  empty unprotected map.
- A nonempty payload whose first byte has CBOR major type 5 (map), and a signature
  of exactly 96 bytes.
- Definite-length CBOR arguments and complete consumption of the evidence buffer.

`original_fields` additionally proves that the returned protected, payload, and
signature slices equal the exact original byte ranges specified by that layout.
The parser does not normalize integer arrays to byte strings or change bytes
before signature verification. Verus checks indexing, additions, length
arithmetic, loop termination, and the field bounds. The bounded integer decoder
accepts 0-, 1-, 2-, 4-, and 8-byte argument forms, including non-minimal forms;
reserved additional information and overflowing or over-limit arguments fail.
Completeness prevents a vacuous implementation that rejects every input from
satisfying the contract.

The production freshness check now calls the checked `fresh_timestamp` function.
Its contract uses mathematical integer arithmetic: a timestamp must be positive,
the current seconds must convert to `u64` milliseconds, and the timestamp must be
within 300,000 ms in the past and 30,000 ms in the future, inclusive. This is
equivalent to the previous overflow-checked, saturating implementation, including
the boundary cases. The clock source remains a native premise; the separate
[checked signed-document parser](ATTESTATION-DOCUMENT.md) supplies the timestamp.

## Supported profile and compatibility

This is an intentionally **definite-length envelope profile**, not all of CBOR
or all possible COSE_Sign1 encodings. Indefinite outer arrays, maps, and chunked
byte strings are now rejected. The previous `serde_cbor::Value` envelope decoder
accepted some of these. This narrowing is exercised by a signed fixture and is
part of the supported profile; it is not a claimed equivalence to every input of
the former decoder. Definite non-minimal length encodings remain supported and
are tested through actual certificate and signature verification.

AWS specifies tagged or untagged COSE_Sign1, ES384, the document structure, and
the attestation validation flow in its [Nitro attestation documentation](https://docs.aws.amazon.com/enclaves/latest/user/verify-root.html).
[RFC 8949](https://www.rfc-editor.org/rfc/rfc8949.html) describes the CBOR argument
and indefinite-length forms. This repository's narrower envelope profile is a
deployment constraint. Acceptance on genuine Nitro evidence remains required;
the proof and locally signed fixtures do not establish which encodings a
particular NSM firmware emits.

The payload remains an opaque original byte span at this layer. A map major-type
prefix alone does not prove that its contents form a valid CBOR map or that there
are no duplicate or trailing payload objects. The checked signed-document parser
and profile checks enforce those conditions after envelope decoding.

## Remaining trusted software

This envelope proof covers only its grammar, original spans and freshness
arithmetic. The separate [document proof](ATTESTATION-DOCUMENT.md) establishes
signed-payload decoding, duplicate-field rejection and COSE Sig_structure
construction. The [certificate and acceptance proof](ATTESTATION-ACCEPTANCE.md)
checks restricted DER/path policy, including key usage, and composes the exact
signed bytes with individual signature checks.

Native curve/scalar validation, SHA-256/SHA-384/ECDSA correctness, AWS root
authenticity, clock correctness and truthful Nitro claims remain premises. Rust/Verus
compilation and standard slice semantics also remain assumptions. No application
`assume`, `admit`, or `external_body` is used by this parser.

## Reproduction and regressions

From the repository root:

```sh
source scripts/env.sh
bash tee/boundary/verify.sh
python3 tee/boundary/check-cbor-proofs.py
cargo test --manifest-path tee/Cargo.toml -p confined-boundary --test cbor --locked --offline
cargo test --manifest-path tee/Cargo.toml -p confined-nitro --lib verify::tests --locked --offline
```

The parser also verifies standalone with `--crate-type lib --no-cheating` against
its actual production source: seven obligations. The 14 mutation checks require
substantive failed obligations for wrong types, length decoding, tag, arity,
algorithm, unprotected headers, payload type, signature length, trailing bytes,
original payload selection, rejection of every envelope, and freshness errors.
Syntax/type failures, solver exhaustion, and timeouts do not count. Runtime tests
cover exact bounds, every prefix truncation of a fixture, all supported width
forms, and clock boundary equivalence. The Nitro fixture suite exercises the
checked parser inside the actual attestation verification route.
