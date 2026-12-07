# Online attestation oracle and finite marginal

The monitored Nitro receipt classifier now has an online adapter to the multi-leaf signing game. When the client selects a verification or collision query, the adapter routes it using the public leaf registrations and prior replies, submits it in the active signing history and records the game's answer. The finite theorem bounds the probability of source-selected queries by the instantiated game loss plus the probability of unmatched executions.

Run the complete boundary and model checks from the repository root.

```sh
python3 proof/online-oracle/check.py
```

The receipt at `target/online-oracle/receipt.json` records the models and source hashes, the exact CryptoVerif probability and time expressions, the Verus results and eleven negative controls.

## Verified interface

`online_oracle` implements the finite channel semantics used by the CryptoVerif game. A leaf opening consumes one seed. Signing consumes fresh signing randomness, signs the SHA-384 digest of the requested original bytes and returns the signature. Verification uses the selected registered leaf, and compares against the signing table already visible at that instant. SHA-256 comparisons test the two submitted byte strings. The quotas apply independently to each leaf's signing and verification channels and globally to the comparison channel. Local refusal of an exhausted or absent channel uses the public quotas. The explicit-answer CryptoVerif model returns false on invalid signature checks and unsuccessful comparisons, so the adaptive program can condition subsequent calls on those results.

`online_policy::public_step` proves that leaf handles, verification counts and comparison counts are reconstructible from the public answers and the channel used. `source_submission` starts with the receipt classifier's actual monitored result. It proves that the next oracle call submits the exact selected query and records a game loss when the archive, available capacity and reached primitive meanings agree. `online_extract::bound` discharges the preceding weighted transcript theorem's unmatched term under those pointwise conditions.

## What is sampled

`finite_oracle` sums integer weights over finite families, allowing duplicate encodings and nonuniform weights. It proves equality of the two experiments for every bounded adaptive program and every observable predicate. One experiment draws an independent leaf coin and signing coin per round. The other draws only the coin required by that round. Unused choices contribute their exact total mass. The `uniform_on` predicate and `unit_atoms` lemma characterize one positive unit of mass per member of a supplied finite encoding alphabet.

`online_entropy::joint_marginal` instantiates those semantics with independently sampled public hash-family parameters, an independently sampled adversary/application tape and the signing and leaf-key laws. The scheduler sees the public hash handles and accumulated public replies. The exact common denominator is

```text
weight(hash384) × weight(hash256) × weight(adversary)
× (weight(leaf) × weight(signing)) ^ rounds
```

With positive denominator the normalized probabilities also agree. `online_loss::joint_bound` tracks the actual monitored queries across all rounds, proves the tracked program projects to the ordinary game's transcript, and bounds their mass by the demand-sampled game's loss and unmatched executions. An unmatched execution records an uncertified source result, archive mismatch, insufficient remaining quota, or a disagreement on a reached hash or signature. Repeated submissions count once per execution.

## Cryptographic and deployment scope

For the explicit-answer game, CryptoVerif proves the same shared loss query under ordinary multi-leaf signatures and collision resistance.

```text
Psha384(time_4) + Psha384(time_3) + Nleaf × Psign(time_2, Nissue)
+ 2 × Nleaf² × Pkeycoll + Psha256(time_1)
```

The running-time functions are in the generated receipt. The public hash handles and encoded leaf/signing coins must instantiate the corresponding CryptoVerif types and uniform or specified key-generation distributions. The deployment must supply the law of real key generation and signing randomness, independence from the adversary/application tape and other private draws, the modeled signature/hash behavior, matched hardware signing records and enough query capacity. Fixed SHA-256 and SHA-384 require a separate justification for their modeled public hash families. A concrete application implementation must realize the public-history program efficiently within the bound's running time. Physical leakage, packet distributions, hardware truth, responder-key reuse and native implementation refinement retain their separate obligations.

The strict positive check covers the entire crate. The controls change the CryptoVerif comparison input, verified message or disclosed signing seed, and exercise the source proof's unused coin mass, generated public key, signature output, routed input, public quota, shared archive, event eligibility and unmatched mass.
