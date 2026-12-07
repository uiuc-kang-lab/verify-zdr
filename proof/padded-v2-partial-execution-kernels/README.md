# Partial original execution kernels

Fix an initial law or a conditional law at an original paired history
and action. Align the certified lower probabilities on complete outcome
identities. Any additional original outcome can be included with zero
lower mass. The actual finite probability laws `P` and `Q` may assign
additional weight to any known or unseen outcome. Qualification binds
the lower probabilities to these original laws and binds a common
outcome to its actual pair of complete local records, including the
authorized views and stop status.

The proof tags precisely `d[i] = min(lower_left[i], lower_right[i])` on
the diagonal as matched. The remaining marginals have the same mass
`R = 1 − sum d[i]`. For positive `R`, an unmarked outcome pair `(i, j)`
receives product mass `(P[i] − d[i]) (Q[j] − d[j]) / R`. When `R` is zero
both residual marginals are zero and the diagonal supplies the whole law.
Product rows stay unmarked even when their outcome identities happen to
agree.

`exact_coupling` proves the projected laws for every original local probe
and identifies the tagged subdistribution exactly. With child values
`v[i]` in `[0, 1]`, `exact_child_credit` gives the certified weighted
continuation `sum d[i] v[i]`. The arithmetic applies to mathematical
reals and therefore to exact rational release inputs.

The executable adapter fills each missing lower-law mass with a separate,
private symbol. This is a way to compute the same common weights for the
graph. Those private symbols do not identify original outcomes or assert
that unobserved deployment mass goes to specific outcomes. The theorem
supplies the credit for any genuine finite completions above the certified
lower probabilities.

`qualify_graph` derives the exact subdistribution premise at the initial
rows and across registered actions from these attachments.
`partial_deployment_gap` applies the
[all-action graph theorem](../padded-v2-execution-kernel-graph/README.md)
to both original arms and the reviewed model cap, with a final clip at
one. It retains complete action and closure premises, normalized original
path marginals, all required graph ballots, and exact source
correspondence. The original graph may still omit credit for a whole
initial or action law. The graph theorem handles noncredited execution,
including subsequent behavior after the matched prefix ends.

The [strict replay receipt](evidence.json) pins the proof and the
adapter and tests for source identity. Set `ZDR_VERUS` to the qualified
Verus executable or launcher and `ZDR_VERUS_TOOLS` to the qualified
distribution directory.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-partial-execution-kernels/check.py
```
