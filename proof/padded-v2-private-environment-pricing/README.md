# Mixing fixed environments over the original private coins

Fix one installed simulator, response cutoff, and assignment of each
positive-weight private environment coin tape to one deterministic
environment. Each qualified component is a checked installed-response
application report for that environment. The component already averages
its original **host** tape law. This calculation averages those component
results over the separate original **private environment** tape law.
[Signed installed-response replay](../padded-v2-serial-release-bound/README.md)

For a component with a checked interval ([l_i,h_i]) for the difference of
the two acceptance probabilities, use that interval. A symmetric-only
component with bound (b_i) contributes ([-b_i,b_i]). An unqualified
component contributes ([-1,1]). Each original private occurrence keeps its
integer weight, including duplicates and zero-weight rows. With positive
total weight (W), the mixed difference lies in
([sum_i w_i l_i/W,sum_i w_i h_i/W]). The reported absolute gap is the
larger absolute endpoint. The separate maximum component bound holds for
any probability weights supported on the same fixed finite component
assignment. Favorable signs in the original weighted bound can cancel
across components, even when the maximum component bound is larger.

The original private tape law must be common to both compared experiments.
The checked component for each tape must realize its deterministic
environment and its original conditional executions on both sides,
including the inner host, setup, and simulator randomness laws. The same
selected public installation and cutoff apply to all components. The
maximum applies to the finite support supplied here. Any claim covering
arbitrary randomized environments requires an independently justified
complete assignment and the corresponding original conditional laws.

Use `compute.aggregate(tapes, reports, installation_sha256=..., limit=...,
environment_by_tape=..., target=...)`. Supply the ordered original
`(private_tape_sha256, weight)` pairs and one entry for every distinct
positive tape in both mappings. `reports` contains checked installed-response
application reports or `None`. `environment_by_tape` contains independently
selected deterministic environment digests. The function validates their
scope identifiers and price intervals and returns exact rational strings.
Signed evidence replay establishes the input byte commitments and authority
before calling this calculator.

```sh
python3.11 -B -m unittest discover -s proof/padded-v2-private-environment-pricing
```
