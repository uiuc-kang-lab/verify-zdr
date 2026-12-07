# Public timing mixture for one decision view

Fix a public view with two elapsed values `fast < slow`. The original
fast mass in each hidden case is `x/N`, with `L ≤ x ≤ H`. A common
public ideal chooses fast when a uniform rank in `[0, 2N)` is below
`L+H` and chooses slow otherwise. The rank proof counts exactly `L+H`
fast ranks. The ideal decision uses the public bounds and rank.

For every common Boolean test of the observation, the absolute gap is at
most **`(H−L)/(2N)`**. Tests accepting both elapsed values or neither
give zero. Tests accepting only one have opposite signed gaps. For any
inclusive deadline with `fast ≤ deadline < slow`, the endpoint cases `x=L` and `x=H`
attain the two signs. Any competing ideal law has a deadline probability
`c/M`, even if it includes other elapsed values or absent returns. If
`c/M` is above the midpoint, the lower endpoint gives the negative
lower bound. If it is below the midpoint, the higher endpoint gives the
positive lower bound. Both are tight at the midpoint. The minimax lower
bound requires both endpoint cases to be feasible under the original
law. An enclosing interval alone supplies the upper bound.

The upper bound also applies to mixtures of two common conditional laws
over full observations. Both arms must use the same fast law and the
same slow law with a common weight scale `K`. For any common Boolean
test, let `f` and `s` be its vote counts in these laws. The signed gap
is exactly `(2x−L−H)(f−s)/(2NK)`. This includes multiple elapsed values
and their correlations with other public or private observations inside
each component. The component-law premise is about full conditional
laws. A bound on fast probability alone does not supply it. The sharp
lower bound extends when a common deadline separates the two components
and the two original endpoints are feasible.

With unequal conditional laws, the comparison can charge their discrepancies
only on the shared portion of each component. A public mixing weight can
then account for unequal fast and slow error allowances.
[Approximate conditional laws](../padded-v2-approximate-mixture/README.md) ·
[Calibrated public weight](../padded-v2-calibrated-mixture/README.md)

This checks one fixed public view. Applying it to the released V2 profile
requires qualifying the original conditional component laws and public
mass bounds at that view, and any other views or actions used in the
application proof. The replay establishes the arithmetic and sampling
rule for a uniform rank supplied in its declared domain.

```bash
python3.11 -B proof/padded-v2-public-timing-mixture/check.py
```

[Strict replay receipt](evidence.json)
