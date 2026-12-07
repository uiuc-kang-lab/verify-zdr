# Conditional risk for the complete setup-population theorem

The calculator reports the bound on the absolute difference between live and ideal acceptance probabilities for the chosen observer. It also reports the maximum success probability of either orientation of the fair-bit guessing experiment. Both use exact integer ticket counts. Values for a real deployment require a population, loss certificates and primitive estimates that describe that deployment. [Complete theorem](../ideal-attestation/setup_population_complete.rs) · [Setup witnesses](../ideal-attestation/setup_population.md)

## Run a synthetic example

```sh
python3 proof/noise-packets/application_risk_checks.py example > /tmp/application-risk.json
python3 proof/noise-packets/application_risk_calculator.py evaluate /tmp/application-risk.json
```

The example uses 10 prefix tickets, of which five reach a matched open handoff, four stop after matching, and one differs. Two rounds with one fair bit each give 40 tickets per arm. The signed packet expression yields five gap tickets after flooring. The two setup witnesses contribute three and one further tickets. The left and right suffix plans contribute four and one. The bound on the absolute acceptance gap is 22/40, or 11/20. Either fair-bit guessing orientation succeeds with probability at most 62/80, or 31/40. The example’s primitive and coupling costs are invented.

## Supply application inputs

```sh
python3 proof/noise-packets/application_risk_calculator.py template \
  --epochs 8 --attempts 3 --setup-limit 2 --suffix-rounds 2 --bits-per-round 1 \
  > /tmp/application-input.json
```

- `prefix.total` is the common original prefix population mass `weight(starts) * prefix_width^prefix_steps`. `matched_open` is the weight of the routed setup law, and `bad` is the first public difference mass. The calculator derives matched-closed mass by subtraction. Supply ticket counts from the same original denominator.
- Each of `arms.left.setup` and `arms.right.setup` supplies its own positive integer refinement `scale` and two disjoint refined counts. `public_first` counts the first public discrepancy. `residual` counts remaining disagreement at matched terminal outcomes. The application needs unequal public labels and unequal residuals on open handoffs. A stronger terminal comparison that also charges unequal closed residuals supplies a conservative bound if the same transport and marginal obligations hold.
- Each arm's `rounds` list contains exactly one `{"public": n, "private": m}` entry for each suffix round in chronological order. These are certified, unnormalized upper bounds on `Plan.public_cap` and `Plan.private_mass` on the matched-open population at that round's own child depth. They already include prefix and history multiplicities. Applying per-visit probabilities directly would use different units. An inactive or fully matched round may contribute zero. Loose upper bounds remain usable.
- `packet` is a sequential **risk** document with the same epochs, attempts, setup limit and suffix rounds. Supply the missing uniform primitive estimates and justify the prefilled exponents and hash carrier for the chosen game. The common cap must cover both signed orientations throughout the stated operation sizes and whole-program runtime. The evaluator checks the selected domain and calls the existing signed-expression calculator at the full population weight. [Packet calculator](sequential_packet_calculator.md)
- With zero matched-open mass, `arms` and `packet` can both be null. The evaluator skips those inputs. With a zero total population, it returns zero integer bounds and JSON null for normalized probabilities.

`evaluate(document)` uses the same input as the command line. `evaluate_with_setup(document,left_summary,right_summary)` fills the two empty setup slots from independently replayed certificates. Each summary contains `total`, `setup_limit`, `suffix_bits` (rounds multiplied by bits per round), `strict` (a Boolean), `scale`, `public_first` and `residual`. The caller must bind each authenticated summary to its correct arm and selected law. The `paired` command consumes the three corresponding files and records each summary's digest.

```sh
python3 proof/noise-packets/application_risk_calculator.py paired \
  /tmp/application-input.json /tmp/left-summary.json /tmp/right-summary.json
```

## Rounding and normalization

Write `T`, `M` and `D` for total, matched-open and bad prefix masses. For `R` suffix rounds of `b` fair bits, `q=2^(R*b)` and each arm has `W=T*q` tickets. For a positive matched population the arithmetic is as follows.

1. Floor and cap the signed packet bound at `min(W, floor(W*numerator/denominator))`.
2. For each setup witness round up once, after combining its losses, to `ceil((public_first+residual)*q/scale)`. Add these two allowances to the packet bound to obtain `G`.
3. Fold each suffix arm's layers from zero by `L[k+1]=2^b*L[k]+public[k]+private[k]`. Let `A` be the sum of both final arm allowances.
4. The bound in tickets is `C=min(W, D*q + A + min(M*q, G + D*q))`. With `M=0` it is simply `D*q`. The outer prefix discrepancy term and the term inside the matched restriction both occur in the theorem.

For positive `W`, the acceptance probability gap is at most `C/W`, and the guessing success bound is `(W+C)/(2W)`. Excess success above a fair guess is at most `C/(2W)`. The calculations use integer and rational arithmetic throughout. The command defaults to materializing at most 8,192 fair bits of ticket counts. Increase `--max-fair-bits` (Python API keyword `max_fair_bits`) when a larger exact report is needed. [Transfer and charged-prefix formula](../ideal-attestation/reached_packet_application.rs) · [Per-round recurrence](../ideal-attestation/joint_header_callback_bound.rs)

The numerical report assumes a common normalized prefix law and public observer, authentic setup occurrence populations, correct causal transport marginals, calibrated per-round public/private bounds and both signed game inequalities. A production interpretation also requires exact program, cost, primitive, issuer, release and deployment correspondence. A scalar summary by itself does not establish these premises. Run `python3 proof/noise-packets/application_risk_checks.py check` to replay the arithmetic, edge cases and input checks.
