# Bound the serial V2 packet gap by qualified same-row ballots

The exact original hybrid fixes the real prefix rows, focused worker row,
and ideal suffix channels. The new stratum cost charges a row's original
weight when its two final ballots disagree after flipping just the
focused bit. This cost is at most the original bit-sensitive reach
charge. A row can reach sensitive traffic and still contribute no cost
when its actual final ballots agree.
[Ballot bound](ballots.rs) · [Original sensitive reach](../padded-sensitive-worker-cost/README.md)

The telescoping proof preserves the original prefix integrations, focus
row weights and ideal suffix draws at each worker. It accepts a qualified
upper on the weighted disagreements in every supported stratum. Exact
same-row enumeration is one way to prove that qualification. The packet
gap can then be bounded directly, in the original denominator, by the
integrated disagreeing mass divided by the roster mass. The two original
optional arms retain their exterior losses and full uncovered allowances.
The theorem uses the exact same selected terminal driver and fuel.
[Application composition](ballot_application.rs) ·
[Original two-arm theorem](../padded-v2-optional-ticket-application/README.md)

A deployment must justify the actual supported packet law and both
ballots for every charged or discharged row, or prove a sound upper bound
over those same original rows. The direct certificate replaces primitive
pricing only for the qualified tester and scope. A single observed native
execution gives no population guarantee.

```sh
python3.11 -B proof/padded-v2-same-row-ballot-bound/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Strict receipt](evidence.json)
