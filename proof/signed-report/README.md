# Signed Nitro report origin

The verified client accepts a report only with a fresh parsed payload, a leaf public key certified under its configured root and a valid signature on the SHA-384 digest of the original COSE `Sig_structure`. The new proof connects those exact octets to the monitored receipt experiment's previously unissued-claim event. It also counts repeated 32-byte client challenges under an independent uniform sampler.

Run the pinned tools from the repository root.

```sh
python3 proof/signed-report/check.py
```

The checker writes the full boundary verification, the CryptoVerif query, its exact time definitions, ten negative controls and the input hashes to `target/signed-report/receipt.json`. The existing attested-receipt replay runs the real signed-certificate fixture and the production client's rejection of its local test issuer.

## From signed bytes to a monitored epoch

- `signed_fields::determinate` proves that any two successful parses of the same original payload yield the same three PCR values, report data, timestamp, certificate bytes and ordered CA bundle. It follows the definite-length grammar, unique field names and unique PCR indices. Different valid CBOR encodings may represent the same claims.
- `signed_origin::accepted_report` starts with the production Nitro client adapter's verified acceptance. The exact original protected header identifies ES384. Equality of the signed COSE structures implies equality of the entire payload. The field-determinism theorem connects a matching signing record to the same measurement and report data used by the client.
- `signed_origin::monitored` calls the existing verified client I/O experiment. For every established attempt it retains the actual checked offer prefix and the same observed final I/O. An unissued-claim event then has a certified leaf and a valid signature and exhibits at least one of four alternatives. The certified leaf is outside the monitored key set, its accepted digest was never signed by that leaf, distinct signing inputs on that leaf have the same SHA-384 digest, or an exact signing entry lacks a matching provisioned epoch. The last alternative checks the archived raw payload, parsed PCR measurement, challenge, responder key and deployment binding. Multiple log entries and legal report replay are permitted.

The signing game gives each of `Nleaf` independently generated honest leaves arbitrary, adaptive raw-message signing queries, up to `Nissue` per leaf. The adversary receives the public keys and can verify and replay signatures. CryptoVerif proves the non-injective correspondence from acceptance on an original signing input to issuance on that same leaf and input, with the following bound under the standard library's ordinary UF-CMA signature and public collision-resistant hash assumptions.

```text
Psha384(time_3) + Psha384(time_2) + Nleaf * Psign(time_1, Nissue)
```

The two hash terms are separate proof steps. The checker retains all three time definitions. Hardware leaf provisioning, a faithful and complete signing/epoch log, the trusted root and clock, secret-key confinement, the relationship between fixed SHA-384 and the modeled hash family, and the native ECDSA and hash implementations remain external obligations. The reduction also keeps the earlier SHA-256 binding-collision and responder-key-reuse terms. A replay within the accepted freshness window is allowed.

## Finite challenge collisions

`challenge_sampling::wins` counts completed tapes, enumerating every possible next draw exactly once. `byte_roundtrip` and `rank_roundtrip` prove a bijection between the full 32-byte strings consumed by `ClientStart::new` and the integers from zero through `2^256 - 1`. For `q` independent uniform draws, `challenge_bound` proves the chance of at least one repeat is at most `q(q - 1)/(2 · 2^256)`. The integer theorem multiplies by the exact number of equiprobable tapes. It includes zero or one draw. For two draws on a two-value alphabet, precisely two of four tapes win.

A collision between distinct positions inspected by an adaptive observer implies a collision in the full tape. Choosing which positions to inspect therefore adds no loss under the same maximum draw count. The production resolver's random-fill call supplies 32 bytes or returns an error. Establishing the independent uniform law for the deployment's entropy source is a separate platform obligation. This bound applies to raw challenges. Public-key reuse remains a separate event.

## Negative controls

The CryptoVerif query fails when the signing log names different bytes, verification hashes unrelated bytes, or the signing seed is exposed. The Verus controls sever the report-data field from its signed payload, drop the SHA-384 collision or the hardware provisioning alternative, substitute a foreign leaf, repeat one sample instead of enumerating the row, discard winning tapes, or truncate each challenge byte.
