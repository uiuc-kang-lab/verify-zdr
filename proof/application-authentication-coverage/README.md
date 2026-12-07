# Partial coverage of native application trials by packet-game runs

A native population and a packet-game population may have different weights, different selection criteria, and different trial counts. This result bounds the chance that a selected released answer lacks attribution to its nominated service. A missing service-return witness is charged explicitly. The proof accepts a partial association and checks how much of each game run it spends across all native trials. [Application theorem](source.rs) · [Finite transport proof](coverage.rs)

## What an association must match

The source-side theorem takes monitored client successes, actual returning service objects, their paired Noise channels and the ordered observation for each nominated call. It applies the existing application theorem to each resolved call. From those source objects it derives whether the service handled the request and produced the output, the 13-field event sequence, and whether another sender elsewhere in the trace could explain a discrepancy. A native trial can contain several releases. Selection, censoring and incorrect attribution count the trial once. [Prior source theorem and eligibility contracts](../application-authentication-bound/events.rs)

A positive association entry must refer to a selected, uncensored native row. Every nominated call on that row must project to the **entire same ordered event sequence** as the independent game row. The comparison includes the sender or receiver site, all 13 typed fields (including ciphertext and plaintext), and any receipt marker. Native and game data can be provided separately. For a resolved source row with no nominated releases the per-call comparison is vacuous. Such a row contributes zero observed failures. Positive allocations from it still consume game capacity. The certificate need not provide a claim that native failure implies game failure. The theorem derives the implication for a matched trial without an alternative sender from the typed source theorem. A run-level match may occur later in the trace. Causal attribution still needs a prefix argument.

A completed, fully observed service return before its response emission is a resolved source outcome. Its marked call may show a client send and open with no marked service send. If the service return itself is unavailable, the row is censored. The checker prohibits associating that row, even when some separately visible packets resemble a game execution. All selected weight on a censored row enters the unmatched charge.

## Two weighted populations

Let **A** be the total native weight, **B** the total game weight and **V** the selected native weight. A native atom of weight a has a capacity of a × B in the common grid. A game atom of weight b has capacity b × A. The partial association assigns nonnegative integer mass to matrix entries subject to both sets of capacities. It can split an atom or combine allocations from several matching atoms. Multiple entries for one pair add together. A game column can spend its capacity only once, including when several native rows have the same trace.

The established inequality uses four quantities.

- **U** is V × B minus the total associated grid mass. It includes all selected censoring, missing associations and unused portions of native atoms.
- **L** is the associated grid mass of native rows with a discrepant nominated call and a matching other sender. U and L are disjoint.
- **I** and **R** are the two directional integer ticket caps, each obtained from the original CryptoVerif expression at the full game weight B. They use the complete game-law failure counts, including game rows absent from the association.
- **T** is the mass of game rows failing both directions. Their union has mass at most **G = min(B, I + R − T)**. The proof first bounds the amount that the partial association can spend on the actual union, and only then applies the directional caps.

For positive B the native incorrect-or-censored ticket bound is

```
min(V, floor((U + L + A × G) / B))
```

Dividing by positive V yields a bound on the selected native probability. With no selected native mass, the count bound is zero and there is no selected conditional probability. With no associations, the bound allows the entire selected population. The two directional caps retain the whole game's denominator throughout, including its common random bit. [Exact directional cost article](../packet-authentication-cost/README.md)

## Data needed to apply it

The native marginal must account for the selected released answers and their nominated service outcomes under the claimed selection rule. In particular, censoring and incomplete observation must be registered. The game marginal must represent the complete unconditioned packet experiment for an admissible adversary. Runtime, primitive costs, port budgets and both correspondence inequalities must apply on that law. A lower estimate for the genuine joint failure mass can replace T in the displayed bound conservatively. The executable calculator uses the joint count in its supplied complete game population.

The proof compares source-derived observations in a common event representation. Applying it to a physical release requires evidence that the return objects, calls, and labels faithfully represent the native operations, including other relevant traffic throughout the observation window. Any abstract field tokens must preserve equality and inequality across both populations. Completeness of a measured population and correspondence to a deployment sampling law are external facts. An arbitrary linkage of rows with matching summary labels cannot establish them. A partial mathematical association can be chosen retrospectively for this distributional inequality. It supplies no online simulator or chronological origin by itself.

## Executable certificate

The JSON document has `schema: 1`, the original packet `game_sha256`, its `budget`, and arrays `native`, `game`, and `association`. A native row has integer `weight`, booleans `selected` and `censored`, and a list of `calls`. Each call uses the prior checker's ordered source markers and event records. A game row has integer `weight` and its own complete `events`. Each association entry has zero-based integer `native` and `game` row indices and `mass` in common-grid units. The two cost documents use the established initiator-receives and responder-receives schemas. [Evaluator](evaluate.py) · [Event format](../application-authentication-bound/README.md)

```sh
source scripts/env.sh
python3 -B proof/application-authentication-coverage/check.py --check
python3 -B proof/application-authentication-coverage/evaluate.py \
  marginals.json response-assumptions.json request-assumptions.json
```

The arithmetic fixture has A = 9, B = 7 and V = 7. A game row of weight 3 supplies 27 grid units to two native rows. The selected uncovered mass is 8 units, comprising 7 for a censored return and 1 from a partially covered row. A different marked release uses 7 units with an alternative sender. The full-game response cap is one and the request cap is zero, giving a selected upper bound of 3/7. A separate fixture has directional caps 3 and 2 with a two-ticket intersection, giving a union cap of 3. These are synthetic regression examples with illustrative cost assumptions. [Examples and rejected certificates](examples.py)
