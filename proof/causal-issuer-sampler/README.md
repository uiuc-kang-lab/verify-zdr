# Sampling restricted issuer responses from a public kernel

The executable sampler uses the ordered public issuance history, the exact currently requested claim, a fixed public table and one eight-bit ticket. The Rust code can serve the existing application's public lookup or run the table's own adaptive claim-and-stop policy. The finite proof calculates the probability of any complete normalized issuer log from those table rows. An operator can bound the distinguishing loss against a finite source law using only source-side counts, including partial lower counts. [Executable sampler](sampler.rs) · [Likelihood theorem](likelihood.rs) · [Application bound](bound.rs)

## What runs

Each public table row contains a complete prefix of reached claim/return pairs, one public claim, and ordered integer weights for normalized responses. Matching checks all fields of each claim, all prior return tags, and every byte of previously published evidence. A matching row with bands of widths 64 and 32 selects the first outcome for tickets 0–63, the second for 64–95 and Missing for 96–255. The same outcome can appear in multiple bands. The public calibration tool rejects allocations over 256. The general Rust operation is total and can be understood as consuming only the first 256 positions. No matching response row yields Missing.

The table's policy uses the last row with the current prefix to select the next claim. If no row matches it stops. A responder given an independently requested claim uses the last row matching **both** prefix and claim. In particular, a different challenge or responder key cannot select an archived document just because another field agrees. A table is fixed before the run and may adapt its choices to the past responses it has published. Concatenating tapes leaves the first segment's choices intact. The Rust `play` returns how many tickets it consumed before it stopped.

The verified `reached` adapter invokes #351's original prefix-only `prepare` on the setup request and public history. No query yields no event. For an actual query it returns exactly that claim and the sampled normalized outcome. The `provider` instantiates #358's typed stateful functionality. Its state is the accumulated public log; neither the private command nor the rest of the current setup enters its calculation. The `original_simulator` theorem covers any sequence of actual typed calls, including absent queries. The `scheduled` theorem identifies its visible log with the self-scheduled sampler when the original public directives follow the chosen common policy at each attempted step. It does not establish that independently deployed applications choose that policy. This issuance-only provider emits an empty private-reply sequence. [Original stateful experiment](../application-issuance-coupling/README.md)

## Probability and error

Let **N** be the public horizon. For each source word **w**, walk only its reached queries. Multiply their matching response ticket counts. A differing next claim, an early stop by the policy, or a word ending while another query is required gives zero. If the policy stops after **k** queries, multiply by **256^(N−k)** for the unused future tickets. The horizon itself ends the experiment even when the policy could continue. The likelihood theorem proves that this integer **L(w)** is the exact atom weight under **256^N** independently uniform ticket continuations. It also proves that each run counts once with its original tape weight.

Suppose the actual source population has total weight **A**. For any collection of distinct complete words with established lower counts **a(w)**, the common numerator is

```
C = sum_w min(a(w) * 256^N, A * L(w)).
```

For positive **A**, every Boolean test of the original normalized issuer operations has probability gap at most **1 − C/(A × 256^N)**. With the full source counts this is the exact total variation, attained by the complete-log test selecting words for which **a(w) × 256^N > A × L(w)**. The proof reuses #358's lossless encoding into visible issuer operations and its checked overlap result. It requires neither a second measured simulator histogram nor pointwise equality of real and simulated feedback. Only observed source words need likelihood evaluations. Two legal source experiments may use the same public table and have different totals or partial coverage. `common_kernel` bounds the gap of any common test by the sum of their two source-only bounds. A zero-weight source gives integer identities but no normalized probability.

## Calibrating and evaluating a finite profile

The helper accepts JSON documents. `claims` maps public names to distinct typed claims. A claim contains `context`, `request`, `response`, `challenge`, `key`, `binding`, and `deployment` (four digests). Each digest uses 64 lowercase hexadecimal digits. A log is an ordered array of `[claim_name, result]` pairs. The possible results are `denied`, `missing`, `malformed`, and `evidence:<lowercase hex>` for 1–16,384 published bytes.

* For `calibrate`, supply `claims`, `plan` and `training`. The plan lists distinct reached prefixes and their chosen next claims. Training rows have `log` and nonnegative integer `weight`. The tool groups each observed response by exact prefix and claim. It assigns 256 tickets by largest remainder; ties follow the result string's lexical order. A planned query with no training samples returns Missing. Output contains `claims` and `rows`.
* For `sample`, supply the calibrated `claims` and `rows` plus `tickets` as a lowercase hexadecimal byte string. The utility returns its ordered public log and the number of tickets consumed.
* For `bound`, supply those `claims` and `rows`, together with `horizon`, `source_total`, and `known` (weighted complete source logs). Each row contains `prefix`, `claim`, and `bands`, an ordered list of `[ticket_count, result]` pairs. Output includes the common and loss numerators and a reduced rational bound. Duplicate known logs are aggregated.

```sh
python3 proof/causal-issuer-sampler/public_kernel.py calibrate training.json
python3 proof/causal-issuer-sampler/public_kernel.py sample tickets.json
python3 proof/causal-issuer-sampler/public_kernel.py bound evaluation.json
```

The arithmetic helper can check that the sum of claimed lower counts fits the declared total. Deployment evidence must establish that each count is a genuine lower count for that word. Fitting frequencies on a training corpus and evaluating the same corpus describes that corpus. A claim about future deployments requires a separate sampling law or uncertainty analysis. The mathematical result also needs each new ticket to be uniform conditional on the public past and the fixed table. The sampler accepts tickets from its caller and makes no entropy claim.

## Native scope and replay

The pinned native service places a 32-byte binding in its request to `/dev/nsm`. The native response proof follows returned document bytes under an explicit successful ioctl-response premise. Those results establish the device-facing boundary and do not assign response probabilities. This public sampler has only its configured evidence bytes. It cannot obtain a new valid Nitro signature for an unseen challenge or key. An empirical table can therefore have little overlap with fresh deployed sessions. No attestation or network call is made during these tests. [Native issuance proof](../nsm-issuer/README.md)

For a table fixed before a fresh conditionally uniform 32-byte challenge is drawn, the chance of even a non-Missing response is at most **D/2²⁵⁶**, where D counts distinct challenge values anywhere in the table. The new `exact_claim` theorem identifies an actual row with the entire claim and prefix. The `fresh_rank_bound` theorem sums all non-Missing replies over the original base-256 challenge ranks. Other claim fields and the response ticket may depend arbitrarily on the sampled challenge. A denial or malformed reply also counts towards this upper bound, so the same upper bound applies to evidence. Duplicate rows contribute a single challenge value. If the source releases evidence on that same reached query with conditional probability z, testing for evidence gives a distinguishing gap of at least max(0, z − D/2²⁵⁶). The current work supplies no observed value for z. This statement requires the fresh challenge to reach the claim unchanged. Post-draw updates to the table and conditioning on successful issuance fall outside it. [Table exposure proof](exposure.rs) · [Previous uniform-challenge and pre-draw exposure law](../ideal-attestation/client_challenge_exposure.md)

The checker runs the pinned Verus dependencies and the complete joint crate with one verification thread, rejects semantic mutations and executes the compiled Rust sampler on all 65,536 two-byte tapes of its local public fixture. The fixture's single evidence byte is opaque test data. A separate exact calculation compares the resulting histogram, all Boolean tests on the covered examples, the partial bounds and the calibration round trip. No fixture observations are used as deployment measurements.

```sh
source scripts/env.sh
python3 -B proof/causal-issuer-sampler/check_sampler.py > /tmp/public-issuer-sampler.json
cmp /tmp/public-issuer-sampler.json proof/causal-issuer-sampler/evidence.json
```
