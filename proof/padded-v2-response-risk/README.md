# First response-choice risk on the original weighted population

Fix one public program, route and threshold, and then choose an
environment. Each row uses its own original setup, alternate packet
row and carried simulator word. The proof starts the actual common
simulator and original alternate driver from their usual fresh
session state. The weighted population must realize the original
installation's joint seed and setup law, including any required
independence at initialization. Duplicate occurrences retain their
own weights. The proof permits dependence between the word, reached
history and protected preparation. It does not assume fresh uniform
digits at the response cut.

A positive-weight row has one of three qualifications.

- A clean row has no original first discrepancy through the full
  scored fuel. This includes a clean stop before a response.
- A response row reaches the first qualified addressed response
  after a matched original prefix. The checked scan starts at the
  original initial state and advances only original steps. It cannot
  skip an earlier qualified response or cross a stop or an earlier
  discrepancy. The recorded enable bit is the original protected
  response-preparation bit. If the installed actuator agrees, this
  category requires the rest of the same scored run to have no
  first discrepancy.
- An unknown row retains its entire original weight as a potential
  first discrepancy. For example, a known response with an
  unqualified continuation can remain unknown.

For every qualifying population, `population_bound` bounds original
first-discrepancy weight above by false positives plus false negatives
plus unknown weight. The two response mistake counts also lower-bound
actual discrepancy weight. Each charged response row has the exact
original `Control` witness at its reached cut. The result uses the
whole original denominator, including stops and unknown rows. A
positive original total permits normalization. `stopped_ballots`
uses the original simulator and alternate packet votes to give both
signs of the resulting whole-run acceptance bound.
[Original actuator and stopped vote proof](../padded-v2-public-response-choice/README.md)

When only separate preparation and prediction masses are available,
`marginals::same_side` gives another upper bound. A mismatch contributes
to exactly one positive-bit margin and exactly one negative-bit margin.
Either sum of same-side margins plus unknown weight therefore bounds
the original first-discrepancy weight. This requires no independence or
common prevalence across environments.

`thresholds::finite_sweep` proves that every public threshold agrees
on any fixed finite list of words with cutoff zero or one plus a listed
word. Cutoff `2^64` admits all words including `u64::MAX`.
`minimum_over_all` transfers minimum loss over those representatives
to all thresholds when the score depends only on those comparisons.
The finite sweep does not establish threshold-independent reachability,
labels, and continuation coverage. For a whole-run risk claim, the
selected threshold still requires original population qualification
in each environment. Reusing the same population and classifications
to optimize a common threshold requires independent justification
that the scored data and eligible certificates apply at those
thresholds.
[Exact weighted threshold calculator](../padded-v2-response-risk-pricing/README.md)

## Replay

Use the same authenticated boundary and roster exports as the public
response actuator with its qualified Rust and Verus environment.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-response-risk/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

Set `ZDR_VERUS` and `ZDR_VERUS_TOOLS` to the qualified launcher and
tools directory. The checker runs one verification worker.
[Strict receipt](evidence.json)
