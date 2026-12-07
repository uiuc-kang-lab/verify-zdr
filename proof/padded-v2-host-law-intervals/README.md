# Exact host tape cap under simultaneous weight intervals

The real and ideal experiments use the same host tape law. Give each original
reviewed tape category a qualified clipped event-gap cap and give the
aggregate residual category cap one. The interval constraints are
simultaneous and feasible, and the category probabilities sum to one.

The absolute weighted gap is at most the sum of probabilities multiplied by
their caps. Its largest value allowed by this arithmetic certificate is
attained by starting each probability at its lower bound and assigning the
remaining mass in descending cap order, up to each upper bound. For any
prefix, the greedy additional mass is the smaller of the total surplus and
the available room in that prefix. Every feasible law assigns at most that
much additional mass to the prefix. Summation by parts with nonnegative
successive cap differences bounds the candidate objective by the greedy
objective. Ties can be ordered arbitrarily.

The integer Verus theorem constructs the feasible greedy weights and proves
both signed gap bounds, exact optimality, and abstract attainment. It allows
any positive common weight denominator and a separate positive common cap
denominator. The reported objective numerator has their product as
denominator. Simultaneous qualification of actual host weights and the
per-category caps comes from the application evidence.

## Threshold certificate

For a real threshold `λ`, define `e[i] = upper[i]` for `cap[i] ≥ λ` and
`e[i] = lower[i]` otherwise. For any feasible real law `p`,

```text
sum p[i] cap[i] = λ + sum p[i] (cap[i] − λ)
              ≤ λ + sum e[i] (cap[i] − λ).
```

The inequality applies to arbitrary real category probabilities and follows
pointwise from multiplying the appropriate endpoint inequality by the
signed coefficient. It is equality when all categories strictly above the
threshold are filled to their uppers and all those strictly below it remain
at their lowers. A greedy law supplies this condition by taking the cap
of the last category receiving surplus mass. Categories at that cap have
zero coefficient, including when a category was only partially filled.
With zero surplus, any threshold at least the largest cap gives equality.

Verus checks this real upper bound and its endpoint equality condition
without any ordering hypothesis. It also checks monotonicity when cap
vectors are aligned by category and their weight intervals are identical.
The maximizing law for the smaller caps stays feasible for the larger
ones, and its nonnegative weights preserve the pointwise cap order. The
larger vector's threshold certificate then gives the claimed maximum
comparison, even when changing the caps changes the greedy order.

The [strict replay receipt](evidence.json) pins the source and verifier
inputs. Set `ZDR_VERUS` to the qualified executable or launcher and
`ZDR_VERUS_TOOLS` to the qualified Verus distribution directory.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3 -B proof/padded-v2-host-law-intervals/check.py
```
