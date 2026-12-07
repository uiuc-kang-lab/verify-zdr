# From per-worker cryptographic bounds to a stopped application test

Fix one application test, a positive common denominator `d`, and a numerator `eᵢ` for each worker. The worker’s normalized cryptographic charge must be at most `eᵢ / d` for the tests induced by that application. The relevant tests fix positive-weight tickets of later workers and use histories from positive-weight earlier rows. The proof allows different budgets and populations per worker, counts duplicate rows with their original multiplicities, and drops zero-weight rows from the local premises. Enumerating the product of the workers’ tickets is unnecessary to state the ceilings. [Worker budget theorem](prices.rs) · [Original hybrid prices](../padded-worker-population/workers.rs)

The local price is the original one-worker comparison fee. Dividing it by the cryptographic scale and worker mass expresses the charge as a probability. Its two first-flight charges, one for each traffic arm, and its weighted continuation charges are given by the existing Noise reduction. A claimed numerical ceiling needs bounds for those primitive tests at their actual time and query budgets, including the cost of simulating the fixed surrounding workers. The theorem introduces no independence of successive host decisions. It retains the independent weighted worker-ticket law used by the original roster. [One-worker fee](../padded-two-starts/two.rs) · [Primitive terms](../padded-odh-traffic/odh_traffic.rs)

For a uniform complete retry tape let `U` be the number of tapes, `M` the original roster mass and `C` the number of copies of each successful rank. Let `R` and `Q` be the real-side history discrepancy and alternate-arm differing-read counts on the roster. Let `FΔ` count the failed tapes on which the two experiments’ final bits differ. With positive masses and cryptographic scale, the confirmed application’s acceptance probabilities satisfy

```text
|Pr[real accepts] − Pr[ideal accepts]|
    ≤ (C M / U) × Σᵢ (eᵢ / d) + [C (R + Q) + FΔ] / U.
```

The proof calls the exact-fill confirmation and bounded-retry theorem for these worlds. It substitutes the normalized worker charges in integer arithmetic before dividing. The failed population keeps its complete tape mass and is charged once through its actual test disagreement. To apply this bound to a release, identify its exterior trials and provider law, price its induced primitive tests, and bound its observable discrepancies. [Application corollary](application.rs) · [Confirmed worlds](../padded-eager-confirmation/README.md)

Use Python 3.11 or later with the native proof environment described in the [joint rank checker](../padded-rank-joint-law/README.md). Run from the checkout root.

```sh
python3 -B proof/padded-roster-advantage/check.py > /tmp/roster-advantage.json
```

The checker rebuilds the boundary and roster and strictly compiles the confirmed worlds, retry theorem and normalized application bound together. Its mutations remove preceding workers’ charges and drop the failed-tape disagreement. [Checker](check.py) · [Strict receipt](evidence.json)
