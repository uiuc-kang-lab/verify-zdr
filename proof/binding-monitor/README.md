# Computational monitor for an unauthorized receipt

The verified client extracts one of two queries from a receipt whose approved responder lacks a unique monitored owner. It can submit the certified leaf, original COSE signing input and 96-byte signature, or two unequal SHA-256 inputs with equal digests. The latter inputs are the two 161-byte binding preimages or the two 159-byte deployment preimages. Both queries enter the same computational game. Leaf coverage, hardware provisioning and responder-key reuse stay visible as separate outcomes.

Run the pinned verifier and CryptoVerif from the repository root.

```sh
python3 proof/binding-monitor/check.py
```

The checker records input hashes, the full Verus run, the joint probability expression, four exact time definitions and ten negative controls in `target/binding-monitor/receipt.json`.

## Source and game

`binding_monitor::monitored` calls the previously checked client I/O path. It retains the actual accepted offer prefix, challenge and storage observations. Each established attempt has a witness for the signed input under the configured trust root. `classify` selects a raw verification query only for a covered leaf with no earlier signing of that input in the supplied archive. A matching signing record with a provisioned epoch supplies a second concrete set of bound fields. The proof follows the nested deployment and report hashes to produce the first unequal preimage pair. When both preimages agree, the proof recovers the same challenge, key, deployment and measurement and checks epoch uniqueness.

`monitor.cv` generates independent secret leaf keys and gives the adversary adaptive signing queries and the public keys. Successful signature verification on a new raw input sets a shared loss flag. Submitting distinct raw inputs with equal SHA-256 digests sets the same flag. CryptoVerif 2.13 proves the probability of any loss in this game is at most

```text
Psha384(time_4) + Psha384(time_3) + Nleaf * Psign(time_2, Nissue)
+ 2 * Nleaf^2 * Pkeycoll + Psha256(time_1)
```

`Pkeycoll` is the signature library's signing-public-key collision term. It concerns the attestation leaf family. The source's responder-key-reuse event concerns independently managed Noise epochs.

## Finite adaptive composition

- `binding_experiment::detect` identifies the first packet discrepancy or unauthorized monitored receipt on the source scheduler's actual history. A witnessed signed event carries the precise query or hardware/key exception. If neither occurs, the response, partial writes and digest-cache simulator agrees with the source and every observed receipt has a unique owner.
- `binding_experiment::reduction` charges at most one category per weighted tape. With arbitrary finite weights, the real/ideal Boolean distinguishing gap is bounded by the mass of an observation difference or unauthorized receipt. That mass is bounded by the first-event category charges, whose sum is at most the total mass.
- `binding_game::coupled` pairs every source tape with a finite game transcript. It checks submission of the extracted query, leaf and signing-table membership in the prefix at submission, and primitive agreement on the reached arguments. A source game charge contributes at most one tape weight to actual game loss or to unmatched submissions. A later signing entry leaves an earlier losing verification visible.

Concretely the exceptional mass is bounded by the sum of packet discrepancies, uncovered certified leaves, unprovisioned signing entries, Noise key reuse, game losses and unmatched submissions. Dividing by the positive total weight gives the corresponding probability inequality. The CryptoVerif expression bounds the game-loss probability when the coupled game marginal is the modeled experiment.

## Remaining obligations

A deployment reduction must realize that game marginal, implement the query submissions in order and bound unmatched submissions and its running time. The source theorem accepts any finite weighted coupling and records these obligations explicitly. Faithful hardware signing/epoch logs, public-key coverage, root/clock trust, fixed SHA-256/SHA-384 and ECDSA implementation refinement, entropy, Noise key reuse, permissible physical leakage and native effects still require deployment evidence. The checked 32-byte binding is over the responder public key already present in the approved offer.
