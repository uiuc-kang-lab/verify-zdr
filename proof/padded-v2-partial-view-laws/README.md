# Partial coverage of the original stopped V2 experiments

For fixed real and ideal stopped laws, let their original total weights be
`L` and `R`. For each distinct complete terminal view `v`, let `a(v)` and
`b(v)` be certified lower bounds on its original weight in the respective
arms. The same ceiling applies to the absolute acceptance gap of every
Boolean test of that view:

```text
1 − sum_v min(a(v) / L, b(v) / R)
```

For example, suppose the two totals are 6 and 10, with certified weights
3 and 4 for the same complete view. That view supplies 4/10 common
probability, leaving a ceiling of 6/10 if all other weights are unknown.
The calculation uses the original totals even when few rows have been
identified. Distinct views include the authorized timing, private
deliveries and any host tape received by the terminal test.

The theorem applies directly to the original finite stopped mixtures,
which may have different setup weights, widths and depths. It requires a
duplicate-free support covering both original laws, positive totals, and
sound lower counts. Unknown counts can be zero. A common view identity
requires equality of the entire authorized terminal view. An observed
session alone supplies no lower probability for its view. Applying this
route across environments still requires the same qualified simulator
and the appropriate scoped execution laws and resources in each environment.
[Original stopped-run theorem](partial.rs) · [Definition of the original
laws](../padded-v2-terminal-view-distance/application.rs)

From the repository root in the proof environment:

```sh
source scripts/env.sh
python3 -B proof/padded-v2-partial-view-laws/check.py
```

The checker stages the original source graph and applies Verus with
`--no-cheating --compile`. It also checks that using the larger arm
credit or the wrong normalization fails verification.
