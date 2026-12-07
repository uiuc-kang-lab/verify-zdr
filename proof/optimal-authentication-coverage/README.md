# Optimal partial association of two finite authentication populations

For two supplied weighted populations, the calculator constructs the smallest residual charge permitted by the existing application-authentication bound. It returns a sparse integer association, a certificate of optimality, and the predecessor’s resulting ticket and conditional probability bounds. If the input also contains a proposed association, the output includes the original residual and ticket bound for comparison. [Calculator and certificate checker](evaluate.py) · [Original bound and input format](../application-authentication-coverage/README.md)

On the two-row public fixture, assigning an unmarked native row to the only compatible column for a marked row leaves two grid units uncovered. Reserving that column for the marked row and assigning the unmarked row to the second column covers all four units. With the fixture’s stated game costs the selected upper bound drops from one ticket in two to zero. These weights, event tokens and costs are synthetic. [Worked and exhaustive examples](examples.py)

## What the optimizer maximizes

Let A and B be the total native and game weights and V the selected native weight. A native row of weight a provides a × B grid units, and a game row of weight b accepts b × A units. The original residual is unmatched selected mass plus associated mass on rows with a marked discrepancy explained by another sender. Useful credit therefore equals V × B minus that residual. Associating a matching-other-sender row merely transfers units between the two charges. Censored and unselected rows cannot have positive association entries. A row whose nominated calls project to different complete histories has no compatible column.

The constructor first groups the remaining rows with nominated calls by their complete ordered game history, including all event sites, the 13 fields and receipt markers. Every row in a group can use every game column with that exact history, including duplicate columns. The constructor fills the smaller of the total demand and capacity in each group. It then spends remaining column capacity on selected, resolved rows with **no nominated calls**. These rows have no observed attribution failure and can match every game history under the predecessor contract. The code splits weighted rows and columns arithmetically, without iterating once per unit of mass. [Construction](evaluate.py)

## Independent certificate

A certificate supplies the positive association entries and two sets of row indices, `native_cut` and `game_cut`. Its verifier first checks that each compatible useful row–column pair touches at least one chosen endpoint. It checks this against the complete event sequences using a direct pairwise comparison independent of the constructor’s grouping. It prices each chosen endpoint at its original capacity. The predecessor’s independent evaluator checks the proposed association for compatibility, capacity, cost assumptions and fail-mass accounting. The certificate passes only when the attained useful credit equals the price of the cover. The masks must cover even eligible edges whose capacity is zero.

The Verus theorem `weak_duality` proves that every admissible competing association earns at most that price. `account` relates the credit exactly to the prior article’s residual. `optimal` and `tickets` prove that a certificate attaining the price minimizes both the residual and the rounded, clipped ticket upper bound. `minimum_bound` applies the original full-game response and request caps, their intersection and the selected count in the same judgment. Ticket rounding can allow ties. The small strict Verus crate includes the original packet-event file and every byte of the original coverage article, followed by one module declaration for this proof. The receipt fixes both the original and the staged source hashes. [Certificate theorem](optimal.rs) · [Replay and negative controls](check.py)

## Run

Use the predecessor’s schema with native/game marginals and both cost documents. The `association` field may be omitted when constructing the optimum. To verify an independently produced certificate, its JSON must contain exactly the `association`, `native_cut` and `game_cut` fields.

```sh
source scripts/env.sh
python3 -B proof/optimal-authentication-coverage/check.py --check
python3 -B proof/optimal-authentication-coverage/evaluate.py marginals.json response-cost.json request-cost.json
python3 -B proof/optimal-authentication-coverage/evaluate.py marginals.json response-cost.json request-cost.json --certificate certificate.json
```

The optimizer fixes the two populations, their selection rule, event observations, resource assumptions and full-game correspondence bounds. Its certificate proves the best association permitted by those inputs. Whether supplied populations represent deployment laws, how observations align with native executions and whether the cryptographic assumptions hold remain obligations of the underlying application proof. A retrospective association supplies a distributional bound and does not construct an online simulator.
