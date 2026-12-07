# Conditional numerical bounds for the selected x86 V2 profile

This article instantiates the original same-row packet and audited
exterior application theorem for the selected one-session x86-64 Nitro
profile. The checker replays both the fixed and serial profile selectors
against their original receipts and records the profile and checker
digests. The profile premises still require faithful deployment laws,
exclusive serial custody, and the original authorized observation and test
semantics.

## Five units under qualified model coverage

Set `D = 65536`. On each admitted original tape, the five ceilings
are the fraction of packet weight without a synchronized ballot
certificate, the real and ideal exterior losses, and the real and ideal
uncovered packet attachment fractions. Each has its own positive original
denominator.

The input predicate supplies the following exact cross products on the
existing original counts, packet record, and audited exterior reserve.
Let `R` be the original packet roster weight, `q` the positive internal
packet precision, and `A[a] = W[a] V[a]` an arm's original root weight
times its full ticket volume.

| Term | Checked ceiling |
| --- | --- |
| Packet | `D * Packet.fee <= q * R` |
| Exterior for each arm | `D * (A[a] - retained[a]) <= A[a]` |
| Uncovered for each arm | `D * audit.uncovered[a] <= R * A[a]` |

At the original empty prefix the checked packet record sets
`Packet.fee = q * U`, where `U` is the qualified unresolved packet weight.
The audit uses `retained[a] = K[a]` and
`audit.uncovered[a] = V[a] * X[a] * R`. Thus the premises are exactly
`U/R`, each `1 - K[a]/(W[a] V[a])`, and each `X[a]/W[a]` at most
`1/D`. The positivity of the original denominators permits cancellation.
The proof combines these ceilings into the actual compact budget. It
replaces only the numerical allowance field in the original witness
and calls the audited and same-row application results using the
unchanged qualified tables, ballots, tests, timing and attachment laws.

`five_on_tape` qualifies each original normalized acceptance pair.
`five_across_class` proves both signed bounds of `5/65536` on the exact
original host-tape law for every admitted lawful policy satisfying the
uniform premises. The ceilings are per tape, and the theorem preserves
the original positive support under any of its original weightings.

## Seven units with bounded deployment transfer

Within each deployed-to-modeled arm, nominate an initial or subsequent
matched cut as the sole possible source of additional disagreement,
with loss at most `1/65536`. The other cuts must preserve all matched
mass. A qualified initializer uses the original deployed and modeled
launch and common-setup laws. A qualified conditional cut applies at
every still-matched original history and admitted action, with original
marginals and the complete terminal test. The initial exception also
works at zero fuel.

The two transfer interfaces use the original tape, policy, and fuel. The
reviewer must independently establish that each transfer model's test
probability equals the corresponding original application acceptance
rate, and that the transferred sources are the actual deployment laws.
The theorem derives the reviewed model gap from the five concrete
ceilings. It then proves the retained-product bound for each arm, adds
the two discrepancy charges through the checked full-horizon coupling,
and derives both deployed gap signs at `7/65536`.
`seven_on_original_tapes` applies this on each positive occurrence and
averages using the exact original weights. Duplicates and zero weights
retain their original positions and masses.

The premises are numerical coverage requirements. The selected archive
and profile replay identify the artifacts and individual observations.
They do not establish the hypothetical fractions or the actual
deployment correspondence used by these corollaries.

## Strict replay

Set `ZDR_VERUS` to the qualified Verus executable or launcher and
`ZDR_VERUS_TOOLS` to the qualified Verus distribution directory. Provide
the original authenticated confined-boundary and roster exports. The
one-worker full replay uses Rust 1.100.0 on Linux AArch64.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-x86-coverage-corollary/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Strict replay receipt](evidence.json)
