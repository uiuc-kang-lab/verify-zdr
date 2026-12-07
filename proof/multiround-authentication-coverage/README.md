# Authentication coverage after repeated public feedback

In a checked two-round example, the best immediate reservation covers 40 of 144 grid units if observation stops after the public request. Keeping that first policy and making the best possible use of later public responses raises coverage to 48. Planning for those responses from the beginning covers **60 of 144**. Under the same illustrative game-cost assumptions, the native upper bound improves from eight tickets in twelve to seven. The retrospective optimum covers 108 and can see complete outcomes. These numbers describe the supplied synthetic laws. [Examples](examples.py) · [One-cut result](../online-authentication-coverage/README.md)

## A single decision rule for every public history

Each run begins with one native trial and one game trial. At each round the game supplies an observed public feedback token. A preannounced readout optionally maps that token to a public class. Looking up the two previous public histories and this new game class selects a lottery over the next native cohort. The rule remembers its actual choice before the next feedback arrives. Histories with identical public observations and identical earlier choices use one policy, including when their hidden terminal atoms differ. The table also specifies decisions for public histories a competing policy could reach, even if the optimal policy gives them zero mass. [Standalone dispatcher](runtime.py)

The supported fields are the previously emitted client request, the received client response, and an empty observation. On the game side the checker regenerates the pinned shared-bit program and verifies both public send ciphertexts on their actual output channels. On the native side it binds the request ciphertext to the delivered client output stream and the response ciphertext to its input stream. Every positive-weight atom must reach each newly required observation in the declared order. Nominated calls on one native atom must agree on its public token. A previously observed field may be read again. A missing cut rejects the specification. Empty cuts remain available for all atoms. Preregistered labels can deliberately hide some information from the decision rule. Optimality is relative to those declared readouts. [Source and public-output binding](check.py)

At every paired prefix, the next game class has the original game law conditional on its own prefix. The native class probabilities likewise have their original conditional marginal from the native prefix. Choice changes which native cohort accompanies the observed game class. It can therefore change future joint rewards. The experiment does not give the policy control over the game’s future transition law or the underlying service transition law. At the final paired history the hidden completions are sampled independently from the two original conditional laws. Other hidden correlations, intervention-dependent transition kernels, incomplete physical observations and the validity of the measured marginals require separate evidence. Fresh private uniform tickets are independent of future feedback. [Evaluator](evaluate.py)

## Backward and forward checks

At a terminal paired prefix, the reward is the conditional probability that the original pair earns useful credit under the two-law authentication theorem. This checks the complete 13-field histories, receipt markers, selection, censoring and matching-other-sender charge. At an earlier prefix the reward of pairing two child classes is their certified continuation value. The solver maximizes the expected continuation over couplings of the two original next-class marginals. It supplies row and column prices whose sum dominates every child value. Equality of attained credit and total price certifies the optimum at that node.

The Verus induction proves an upper bound against any feasible policy on those same public histories, using the one-cut weak-duality theorem at each state. Both policies use the same terminal reward. The checker constructs an exact integer representation of each conditional probability and reward. With a common transition unit D, a value with h rounds remaining is scaled by the reward unit times D to the power h. This puts all sibling continuation values on the same grid. Finer finite randomized policies can use a common refinement of the two grids. [Finite-horizon proof](bellman.rs)

The forward replay reconstructs the complete joint terminal law, including missed or unselected pairs. It rechecks every original native and game atom’s marginal individually. It then submits the successful association to the actual two-law evaluator. The two directional 40-term expressions and their failure intersection apply **once on the original whole game** for this trial, with no per-round cryptographic charge. Only the native marginal is scaled when clearing fractional successful masses. The original integer-ticket conversion and conditional-selection denominator are preserved. The retrospective comparison is a separate evaluation on the same laws. [Two-law bounds](../application-authentication-coverage/README.md)

## A case where immediate optimization loses

The four histories have distinct request and response ciphertexts. On the first round the native observer sees one announced binary class of the request, and the game observer sees a different binary class. Their respective four atom weights are (2, 4, 1, 5) and (5, 4, 1, 2). Both have total weight twelve. The second public response identifies its full type. Each initial class has 72 grid units, giving exactly 73 integral first-round tables. Enumerating all 73 verifies both strict preferences.

| First-round policy | Credit using its best second round | Native upper tickets |
| --- | ---: | ---: |
| Best immediate credit | 48 | 8 |
| Equal mixture of both first-round choices | 54 | 7 |
| Best two-round credit | 60 | 7 |

On one reachable public history, observing the first possible second response selects native cohort `response 01`, while observing the other selects `response 00`. The mixed policy also exercises the reverse dependency. The same two game observations can accompany two different first-round native reservations, and the second native choice respects the reservation actually made. [Executable example and controls](examples.py)

## Computation and replay

The offline solver enumerates both public prefix trees. At depth t it checks every pair of different side-specific prefixes, so the number of states is the sum over t of the product of the two prefix counts. Each nonterminal state solves a transport problem over its child-class pairs. The explicit trees can grow exponentially with the horizon for branching populations. Full prefix keys, descendant tables and exact rational or lifted-integer arithmetic also have storage and bit costs.

After the rule has been computed, the standalone dispatcher reads only its frozen table, the new raw public token and its own independent draw. It stores the observed prefixes and the previously obtained raw fields. With this implementation, it hashes and copies each prefix, scans the local game buckets, and scans the native ticket intervals in the selected bucket. That online work depends on prefix and token sizes, local class counts and ticket widths. The proof gives a finite-instance policy and bound. It supplies no uniform efficient deployment simulator.

An input has `marginals` in the predecessor’s format and `rounds`, an ordered list of objects with `native` and `game` readouts. Each readout has a `field` from `empty`, `request`, or `response`. An optional `labels` dictionary for a wire field maps each positive-support token to its public class. The result includes a certificate, a rule suitable for independently scoring a fixed policy, and a `dispatcher` object for live use. The standalone program takes one JSON token per line and writes the next chosen cohort immediately.

```sh
source scripts/env.sh
python3 -B proof/multiround-authentication-coverage/check.py --check
python3 -B proof/multiround-authentication-coverage/examples.py
python3 -B proof/multiround-authentication-coverage/evaluate.py law.json response-cost.json request-cost.json
python3 -B proof/multiround-authentication-coverage/evaluate.py law.json response-cost.json request-cost.json --certificate certificate.json
python3 -B proof/multiround-authentication-coverage/evaluate.py law.json response-cost.json request-cost.json --assess-rule rule.json
python3 -B proof/multiround-authentication-coverage/runtime.py dispatcher.json
```

All four single-round combinations of empty and request cuts reproduce the preceding solver’s scaled bound. A zero-round check and an added uninformative round exercise boundary cases. Negative controls cover ambiguous public histories, missing or out-of-order feedback, omitted alternative continuations, private lookahead and invalid prices. [Verification receipt](evidence.json)
