# Calibrate the public weight of a two-component mixture

Assume qualified uniform discrepancy ceilings `df` and `ds` in `[0,1]` for
the fast and slow components, and a qualified original fast-mass interval
`[l,h]`. Use one public ideal fast weight `m` in `[0,1]`. The certificate
charges unmatched component mass and the discrepancy ceilings on the
matched component masses.

```text
C(p,m) = |p-m| + min(p,m) df + min(1-p,1-m) ds
```

`endpoints` checks that for every `p` in the original interval, the maximum
of this cost is attained at `l` or `h`. The cost is the larger of two affine
expressions. Writing `a = 1-df` and `b = 1-ds`, the worst endpoint cost is
the larger of `ds+b*m-a*l` and `ds+b*h-a*m`.

`minimax` verifies that the following public choice is in the original
interval and minimizes that maximum over every public weight in `[0,1]`.

```text
m* = (l (1-df) + h (1-ds)) / (2-df-ds)
```

The costs at both endpoints equal the optimum at `m*`. If both discrepancy
ceilings equal one, `unit_components` gives cost one for every weight. The
certainty and attainment statements concern the arithmetic certificate. Use
as a deployment upper bound requires the actual original weight interval,
component correspondence and discrepancy ceilings over the stated policy
and test class.

Replay with the configured Verus environment.

```bash
python3 -B proof/padded-v2-calibrated-mixture/check.py
```

The one-worker replay compiles the strict proof. Its controls reject
ignoring the upper endpoint and choosing an unweighted midpoint for
unequal component ceilings. [Strict receipt](evidence.json)
