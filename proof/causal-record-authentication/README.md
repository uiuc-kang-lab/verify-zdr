# Accounting for accepted first Noise records

For a successful numerical opening under the 32-byte traffic key, nonce zero and empty associated data, `source_or_fresh` checks two possibilities. An earlier encryption returned the exact ciphertext under the same key, nonce and associated data, or the ciphertext is fresh at this opening. In the earlier-return case, the opened plaintext equals that encryption's input. The witness is an actual ordinal in the supplied history with its original session label and direction. Equal keys in different sessions or roles share a history for this check. Several identical returns can each be a valid witness. [Accounting and replay](auth.rs)

## From the endpoint to a history row

`causal_record_source::emitted` turns the actual encrypted emission's transport, plaintext and ciphertext into a genuine encryption row under its send key. It uses the checked permitted-emission and provider contracts. `opened` records the result of the receiving transport's incoming operation under its receive key, for both success and rejection. The direction is derived from the transport role. The enclosing caller provides the session identifier and must associate the actual occurrence with the correct location in its finite history. Omitted encryptions could make an old ciphertext appear fresh. A deployment interpretation therefore requires a complete appropriately ordered log for the selected numeric key, including disclosures. [Endpoint bindings](source.rs) · [Numerical provider](../duplex-traffic-keys/README.md)

## What the per-key experiment does

Given a prefix and the current opening, `project` retains every earlier operation on the same numerical key. Its questions carry their original global positions, labels, nonces, associated data and request bytes. A prior encryption supplies its plaintext to the experiment. A prior opening supplies its ciphertext. The returned ciphertexts and opening answers are recomputed inside `advance`. For the first-record domain it calls the parent's numerical ChaCha20-Poly1305 specification. The `OtherDomain` interface supplies any other nonce or associated-data computation appearing in the history. Exposure is charged and remembered.

`reduce_fresh` proves that the capped experiment returns the same numerical answer at this very occurrence. The projected encryption table equals the earlier recorded outputs. Encryption, opening and disclosure counts equal their source counts, including rejected openings. The experiment refuses the first query exceeding any cap. An undisclosed fresh accepted ciphertext registers a win at this query, and its position becomes the first winning position if none was recorded earlier. A disclosed-key acceptance receives its observed answer without a new clean win. Future encryption and disclosure events never enter the construction. `query_at`, `query_origin`, `query_prefix`, `return_at` and `return_origin` recover the original positions and byte contents through any stopping point, including repeated queries.

The experiment independently detects any two prior encryptions under the same numeric key and nonce, even with different labels or associated data. A conventional nonce-respecting INT-CTXT bound can be applied only with its nonce discipline, key distribution, permitted oracle responses, exposure model and resource limits established. This particular verifier-only experiment returns the full mathematical opening answer. A bound proved for a different oracle interface needs a corresponding simulation. Selecting and grouping hidden numeric keys is a proof operation. Implementability of that selection from public information, the deployed history's completeness and any concrete failure probability are additional obligations. [Experiment and nonce accounting](auth.rs)

## Replay

```sh
source scripts/env.sh
python3 -B proof/causal-record-authentication/check.py --check
```

The replay stages the complete numerical provider proof, checks the enlarged crate with one Verus worker and `--no-cheating`, and compares eight semantic mutations with their expected proof failures. A public recording fixture opens three fixed records with Python's `cryptography` package and checks five stopping points covering rejection, duplicate bytes under a different role, a later encryption and a later exposure. All fixture keys and messages are public. [Recording](recording.py)
