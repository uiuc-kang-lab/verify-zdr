# Shared threshold for qualified response populations

The calculator minimizes the worst local response-prediction miss
allowance over a finite, enumerated environment family. Every environment
uses the same installed limit. The Rust selector enables a response when
the original `u64` word is strictly below the finite limit. A null limit is
the Rust `None` case and enables all words.
[Original response selector](../padded-v2-public-response-choice/response_choice.rs)

Use a protected JSON object with format
`fv-zdr/padded-v2-response-risk-populations/v1` and an ordered
`environments` array. Each environment contains an ordered `rows` array.
An original occurrence has a nonnegative integer `weight` and one of
these classifications.

| `kind` | Other fields | Local miss charge |
| --- | --- | --- |
| `response` | Exact integer `rank` in the `u64` range and Boolean `prepared` | The original weight when the chosen enable bit differs from the protected preparation bit. |
| `no_prediction` | None beyond `weight` | Zero on a qualified original path with no local prediction. |
| `unknown` | None beyond `weight` | The entire original weight at every cutoff. |

Each denominator includes all original occurrences, including stopped
runs and unknown rows. Equal ranks can repeat with different protected
preparations and weights. No independence or uniformity of ranks is
assumed. The calculator starts with cutoff zero and updates the exact
weighted counts at each observed `rank + 1`. The rate of each
environment is constant between those changes. On ties it chooses the
smallest cutoff. The report lists aggregate allowances in input order and
omits individual occurrences, preparation bits, and supplied ranks.

The caller qualifies the same populations, weights, and classifications
for every candidate cutoff before this optimization. Install the chosen
limit before the admitted executions and keep it fixed across the
enumerated environments. The installed limit is part of the simulator:
its selection must be independent of the protected input of the live
session. Protected calibration rows and preparation bits stay with
the reviewer. A classified row
needs the original first reached response decision with its actual rank
and preparation. If a candidate can already affect the path leading to
that decision, support for the row must apply across every candidate
credited by the replay. The calculator establishes the local allowance
for the enumerated family only. Applying this to the whole run also
requires qualified coverage or a separate charge for all other first
differences, including after a correct prediction.

For the original bounded driver, a reviewer can check the prefix up to
the first publicly routed response once per original occurrence. Every
threshold reaches the same address and, at a qualified cut, the same
original preparation. A run with an earlier publicly routed but unqualified response
needs its own evidence before any later response can be used. Thresholds
that agree on the carried word also give the same stopped ballots on
that run. To lift this equivalence to a population, include every
positive-weight original word, including words on unknown and stopped
rows. [Threshold-prefix and complete-run proof](../padded-v2-threshold-prefix/README.md)

Use `--limit` to replay a previously installed threshold against the
supplied populations. Pass a decimal `u64` or `all` for the Rust `None`
limit. The report has scope `finite_enumerated_installed_response_risk`
and prices that exact limit without searching for another one.
`price_fixed(document, limit)` provides the same operation in Python and
uses `None` for `all`.

Fixed-limit replay works with separate validation populations or with
original populations qualified only at the installed threshold. In both
cases the caller establishes that the supplied rows are the original
weighted laws under that threshold and that calibration did not use the
live session's protected input. The same residual coverage requirements
apply to a whole-run use of this report. Omit `--limit` to minimize over
all thresholds using the candidate-independent qualification above.

```sh
python3.11 -B proof/padded-v2-response-risk-pricing/price.py \
  "$PROTECTED_POPULATIONS" --sha256 "$SELECTED_POPULATIONS_SHA256"
python3.11 -B proof/padded-v2-response-risk-pricing/price.py \
  "$PROTECTED_VALIDATION_POPULATIONS" --sha256 "$VALIDATION_SHA256" --limit "$INSTALLED_LIMIT"
python3.11 -B -m unittest discover -s proof/padded-v2-response-risk-pricing
```
