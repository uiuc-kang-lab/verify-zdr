# Raw deployment policy produced by the normal packager

The normal Nitro build passes the `deployment.json` produced by `package.py prepare` into `package.py policy`. The manifest members occur in insertion order. The output wraps that manifest under the first top-level key, then writes the three PCR properties. Python uses two-space indentation and writes a final LF. In this profile the artifact digests and PCR values use fixed-width lowercase hexadecimal ASCII, the version is 1, and the supported model byte count is 1192099840.

`release_policy_wire::encode` constructs that 675-byte representation from the three SHA-256 artifact digests and three 48-byte PCRs. `recognizes(raw, fields)` accepts exactly when every input byte equals the encoding of those fields. The mathematical form is `wire(fields)`. The proof of `injective` establishes that if two encodings agree as raw bytes, all six input arrays agree. The article builds in a `no_std` crate using `alloc::vec::Vec`.

`project(raw, fields, i)` proves the length and identifies each hexadecimal substring in a matching document. Offsets are zero-based and right-exclusive.

| Index | Typed property | Raw byte range |
| --- | --- | --- |
| 0 | manifest.executable_sha256 | [62, 126) |
| 1 | manifest.model_sha256 | [150, 214) |
| 2 | manifest.tokenizer_sha256 | [242, 306) |
| 3 | pcr0 | [355, 451) |
| 4 | pcr1 | [465, 561) |
| 5 | pcr2 | [575, 671) |

`hex_pair` identifies each byte’s hexadecimal characters with `digit(byte / 16)` and `digit(byte % 16)`. These spec functions let downstream proofs consume the actual substrings from the pinned raw file.

The encoder describes the serialization even for hypothetical field values. The real measurement checker also rejects all-zero PCRs and restricts the CLI hash algorithm. The normal build also fixes the approved model, checks the service and tokenizer, and authenticates the release through its separate validator. A matching byte representation alone supplies no attestation, signature or provenance.

An external manifest submitted directly to `package.py policy` can have another insertion order. A file with different whitespace, key order or case can be semantically equivalent for other consumers. The exact recognizer here applies only to the specified byte profile. The executable fixtures demonstrate that the real packager can produce reordered JSON representing the same property values.

The checker pins the relevant packager, build script, gate and verifier. It verifies the normal manifest expression’s field order and checks the actual bytes from `package.policy` on three public fixtures, including the repository model digest and tokenizer digest. It exercises every alternative single-byte substitution, proper truncation and one-byte suffix on one fixture and checks signed-field substitution, version, size, ordering and whitespace changes. The Verus result covers typed byte construction, recognition and injectivity. The executable comparisons and source pins supply the connection to the Python serialization path.

```bash
source scripts/env.sh
python3 proof/release-policy-wire/check.py --verus "$ZDR_VERUS"
```
