# Preserve the original weighted first-DDH endpoints

The weighted theorem applies the exact X25519 pair-law transfer to two
Boolean tests per context. It sums both signed inequalities with the
original nonnegative weights. This preserves repeated contexts, zero
weights and the total mass. For positive mass and normalized probabilities,
the signed difference changes by at most twice the pair sampling distance.
[Weighted transfer](weighted.rs) · [Exact sign-class variation](../x25519-signed-class-variation/README.md)

The original endpoint adapter fixes each caller context and reference
ticket while applying the pair transfer to the two secret draws. It
identifies both original `extract::count` endpoints, including the exact
context weights, independent reference tickets and unused deck multiplicity.
Each branch computes the original fixed Noise-name HMAC and expansion and
calls the original continuation. The independent branch retains its
original reference selector. [Endpoint bridge](original.rs) ·
[Original first-extract split](../padded-public-salt-extract/README.md)

This bridge requires the original population to enumerate the clamped
scalar indices, and its two public names and related encoded point to
factor through the stated sign-class selectors. Applying a reviewed
uniform-DDH bound also requires the canonical curve interpretation of the
selectors on all uniform nonzero classes, the same independent reference
law and the complete tester's resource bound. A zero-inclusive challenger
needs a separate identity treatment. The fixed-public-salt extractor
advantage remains a separate computational input.

```sh
python3.11 -B proof/padded-first-ddh-weighted-transfer/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Strict receipt](evidence.json)
