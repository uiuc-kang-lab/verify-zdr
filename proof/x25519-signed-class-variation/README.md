# Exact variation for honest X25519 sign classes

Let `N = 2^251`, `c = 27742317777372353535851937790883648493`, and
`L = 2N + c`, the order of the prime subgroup. An RFC 7748 clamped scalar
is `8(N+i)` for one index `0 <= i < N`. Relative to the generator
obtained by multiplying the RFC base point by eight, take the smaller of
`N+i` and `L-(N+i)` as its canonical nonzero sign representative.
The article uses the existing checked byte encoding and quotient predicate.
[Clamped bytes and quotient](../../tee/boundary/src/public_key_sampling.rs) ·
[Curve kernel evidence](../public-key-sampling/README.md)

The `M = (L-1)/2` nonzero sign classes are the representatives from
1 through `M`. The clamped law covers `c+1` through `M` once each
and covers `N` through `M` a second time. This gives exact variation
`c/M` from uniform on the nonzero sign classes. For two independent
clamped draws, the exact variation from two independent uniform classes
is `1 - ((M-c)/M)^2`. The proof bounds each sign of the difference for
any Boolean test and exhibits an event attaining each distance.
[Single and paired finite bounds](variation.rs)

The pair bound transfers any test computed from the two sign classes.
For a DDH game that uses corresponding encoded public and shared
Montgomery coordinates, `transfer_gap` charges twice the pair distance
when both endpoint laws change. The uniform law in the theorem starts
with nonzero exponents. If an external challenger samples the identity,
that case needs its own charge. The choice of independent reference
point and the resulting DDH and fixed-public-salt extractor advantages
remain inputs. Applying the result to live samples requires the
original independent uniform clamped draws, including the admitted
public conditioning.

```sh
python3.11 -B proof/x25519-signed-class-variation/check.py BOUNDARY_EXPORTS
```

[Checker](check.py) · [Strict receipt](evidence.json)
