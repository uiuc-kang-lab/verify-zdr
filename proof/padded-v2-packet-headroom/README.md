# Exact per-tape packet headroom

The release cap adds the packet charge, both audited exterior losses, and
both uncovered charges, then caps the result at one. The packet term takes
the smaller of the already qualified packet ceiling and the fraction of
original units with a possible packet disagreement.

Let `N > 0` be the original unit count and `D > 0` a common denominator
for the target, the already qualified packet ceiling, and the four fixed
charges. Write their numerators as `T`, `Q`, and `F`, with `F` the sum of
the four fixed numerators. With `B` bad units, the cap in units of `1/(N D)`
is `min(N D, min(N Q, B D) + N F)`.

| Condition, in order | Maximum allowable bad units |
| --- | --- |
| `T = D` | `N` |
| `T < D` and `F > T` | Infeasible, even at zero bad units |
| `Q <= T - F` | `N` |
| Remaining case | `floor(N (T - F) / D)` |

`exact_count` proves acceptance against the clipped target if and only if
the original integer count is at most the returned limit. `maximum_in_domain`
proves that a returned limit is attained, that the next integer exceeds the
target whenever it belongs to the original population, and that infeasibility
rejects even at zero. Equality at the packet ceiling qualifies the whole
population. The common denominator need only represent the supplied rational
terms exactly.

The result inverts the numeric certificate for one original tape and fixed
qualified charges. Source qualification, the law of any residual sample,
and aggregation across tapes are separate premises of the release.

The [strict replay receipt](evidence.json) pins the proof, verifier, and
negative controls. Set `ZDR_VERUS` to the qualified executable or launcher
and `ZDR_VERUS_TOOLS` to the qualified Verus distribution directory.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3 -B proof/padded-v2-packet-headroom/check.py
```
