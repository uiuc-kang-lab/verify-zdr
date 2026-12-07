# Policy-uniform disagreement rows for the original singleton packet

Fix the original terminal experiment, one roster worker, host tape, terminal
test, fuel, and allowed public choices. Let `charged(j)` be a fixed predicate
on the original weighted row indices. It must include every positive-weight
row where the actual ideal and real packet ballots disagree for any lawful
adaptive host policy. The policy witnessing disagreement may depend on the
row. The original experiment continues to run each policy on its own
permitted history with the same fixed host tape for both arms.

`union_rows` describes the exact existential union. `union_covers` proves
it satisfies the inclusion premise. `envelope_contains_union` proves that
any other valid predicate contains that union on positive support.

`original_packet` uses the existing `hybrid::ballots::packet` on the
same original singleton rows, channels, driver and fuel. Its roster mass
is `R`, the original worker law's mass. Its fee is `precision * U`, where
`U` is the sum of the original weights of charged rows. The original
packet middle inequality gives both signs of the acceptance difference.
`per_policy` applies a cap when `precision * U <= R * cap`.
`terminal_across_policies` checks the same signed cap for every lawful
policy in the actual terminal experiment family.

The row predicate and its universal inclusion need separate qualification.
For example, a certificate of matching ballots across all lawful policies
can justify excluding a row for the fixed terminal test. A native capture
can show one reached cut. These theorems place no sampling or independence
assumption on the deterministic packet charge.

With the authenticated boundary and roster exports and Verus configured,
run the one-worker strict replay.

```bash
python3 -B proof/padded-v2-policy-disagreement-envelope/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The negative controls reject omitting the original row inclusion premise
and erasing its original multiplicity. [Strict replay receipt](evidence.json)
