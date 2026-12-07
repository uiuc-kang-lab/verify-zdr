# Exact packet headroom under the original tape weighting

Consider the weighted average of the clipped five-term V2 caps. Fix each
other tape's qualified cap and all four exterior and uncovered charges on
the selected tape. The selected tape keeps its original population `N` and
its independently qualified packet ceiling.

Write the global target as `T/D` with `D > 0` large enough to represent the
fixed rational terms exactly. Let `M` be the total weight of the original
tape sequence, `W > 0` the sum of the weights of every occurrence of the
selected tape, and `O` the sum of the other occurrence weights multiplied by
their fixed clipped cap numerators at denominator `D`. The exact available
local target is `(M T - O)/(W D)`. A negative target is infeasible even with
zero bad units. A target at least one allows all `N`. In the remaining case,
scale the packet ceiling and the four fixed charges to denominator `W D`
and apply the [checked per-tape inversion](../padded-v2-packet-headroom/README.md).
Duplicate tape occurrences retain their original mass, and zero-weight
occurrences contribute zero. `exact_count` proves the exact acceptance
criterion and `maximum_in_domain` checks the first excluded integer.

For a shared original population across all tapes, a proposed common
floor `J` and certified lower bad counts `L[t]` determine a minimal
allowed vector `B[t] = max(J, L[t])`. The weighted clipped cap is monotone in
every count on the original positive support. Thus a feasible vector with
floor `J` exists exactly when that minimal vector fits. A feasible floor
whose immediate successor fails is the greatest feasible floor.
The proof also permits extending any tape's count to `N` when its clipped
cap is equal at the two counts. This extension preserves the weighted cap
and the lower-count constraints. The theorem applies to the arithmetic
certificate and the original weighted sequence. Qualification of the
supplied caps, censuses, and any sampling law is separate.

The [strict replay receipt](evidence.json) pins both arithmetic proofs and
their verifier inputs. Set `ZDR_VERUS` to the qualified Verus executable or
launcher and `ZDR_VERUS_TOOLS` to the qualified Verus distribution directory.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3 -B proof/padded-v2-weighted-packet-headroom/check.py
```
