# Charge a bounded discrepancy in each original packet rate

The existing signed bound combines the real and ideal deployment losses with the original stopped packet fee. This extension accepts a bounded difference between the modeled rate used by each outer comparison and the exact ballot rate of the original scored packet tester. Each difference is measured by cross multiplication on the original outer total and packet roster mass. [Original composition](../padded-host-envelope-composition/README.md) · [Discrepancy proof](gap.rs)

For outer counts `a` and `b` and packet record `p`, let `slack_real` bound `|a.modeled × p.roster − p.real × a.total|` and let `slack_ideal` bound `|b.modeled × p.roster − p.ideal × b.total|`. The proof adds `p.precision × (slack_real × b.total + slack_ideal × a.total)` to the existing numerator for each sign of the deployment gap. The denominator remains `p.precision × p.roster × a.total × b.total`. At zero slack the proof recovers the existing theorem. The checked unequal-mass example attains the augmented bound, which requires both discrepancy terms.

A finite witness can bound each cross-multiplied gap by the original unresolved weight. Its two ballot columns keep their original accepted masses on their common integer scale, and its rows include the full original mass. Rows whose ballots are certified equal contribute zero to the slack; all other rows contribute their full weight. The witness leaves the source of the certified marginal equalities to the application. It can therefore account for unresolved observations while retaining the original scorer, its ballots and denominators.

Run the standalone strict replay with the pinned Verus toolchain.

```sh
python3.11 -B proof/padded-bounded-packet-rate-gap/check.py
```

[Checker](check.py) · [Verification receipt](evidence.json)
