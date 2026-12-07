# A common randomized vote on two complete predecision-view laws

Let two finite weighted populations have positive masses $A$ and $B$, possibly unequal. Each row records its actual Boolean vote and projects to everything the policy can use at the decisive cut. The two arms can use different row types and different projections into the same view type. For a scheduler that matters to the vote, the view includes its disclosed inputs and prior state. A stopped row contributes its terminal view and actual vote. No row needs to be paired with one from the other arm. [General margin theorem](kernel.rs)

Write $P,Q$ for the normalized view histograms, and let one fixed decision rule produce a Boolean vote from the view and a fresh independent draw from the same finite coin law. If the actual accepting probabilities are $p_L,p_R$ and the absolute errors in the two simulated accepting probabilities are $e_L,e_R$, then

$$
e_L+e_R \;\ge\; |p_L-p_R|-\operatorname{TV}(P,Q),\qquad
\max(e_L,e_R) \;\ge\; \tfrac12\max(0,|p_L-p_R|-\operatorname{TV}(P,Q)).
$$

The proof fixes each fresh coin value and applies the existing finite-law event inequality to the common vote and its complement. Averaging over the original coin weights bounds either direction by the same total variation. With atom weights $a_v,b_v$, its numerator on denominator $AB$ is the sum of $\max(0,Ba_v-Ab_v)$ over distinct views. The earlier overlap proof already identifies this as the mass outside the complete common histogram. A particular pairing can disagree even when the two histograms coincide. [Finite-law event bound](../../tee/boundary/src/receipt_public_law.rs) · [Complete overlap identity](../ideal-attestation/header_overlap.rs)

The specialization scores the earlier request-presence theorem’s exact weighted `actual_left` and `actual_right` fields. It also sums each simulated vote on those same original rows with the full fresh-coin multiplicities. Its view type admits reached and stopped outcomes with separate payloads. In the unequal-arm theorem the common integer denominator for both errors is $ABN$, where $N$ is the total coin weight. The integer inequalities also hold when a total is zero. Probability statements require positive totals. [Stopped complete-vote specialization](marginals.rs) · [Original votes](../padded-request-presence-test/presence.rs)

The result applies when the eventual scored vote factors through this view and the common fresh draw. Randomness already correlated with the view through earlier interaction must be represented by the strategy state or justified by a common conditional vote distribution. An actual lower bound for an application still needs its two view laws, lawful scheduler information, and correspondence of the eventual vote to this rule. No deployment frequency is inferred. The earlier response-deadline theorem already handles full-view overlap for its distinct header ballot. [Response-deadline theorem](../v2-response-deadline/README.md)

Run the checked proof with the repository’s pinned Verus launcher and toolchain:

```sh
python3 -B proof/padded-predecision-kernel/check.py > /tmp/predecision-kernel.json
```

[Checker](check.py) · [Strict receipt](evidence.json)
