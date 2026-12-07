# Clip each conditional allowance before averaging

An original V2 tape row records acceptance counts and totals in both arms.
The counts lie between zero and their own totals, so the absolute difference
of normalized acceptance probabilities is at most one. The checked
`clip_row` lemma therefore replaces a qualified raw allowance `B(z)` by
`min(B(z),1)` on the same tape. It preserves both ballot counts, arm
scales and original tape weight.

`average_clipped` instantiates the original mixture theorem with those
rows. For positive total tape mass, dividing its signed inequalities by
the common scale and original mass gives a ceiling of
`sum_z w(z) min(B(z),1) / sum_z w(z)`. This can tighten a complete
application bound when some tapes have raw allowances above one and
others below one. With two equally weighted tapes having raw ceilings
two and zero, the weighted ceiling is one half. Each raw ceiling still
requires qualification for the claimed host class and original source law.
[Proof](clipped.rs) · [Original tape mixture](../padded-scored-host-tape-mixture/README.md)

The [strict replay](check.py) verifies the original mixture, both signed
inequalities and preservation of the exact ordered tape law, including
duplicates and zero weights. Its control rejects replacing an allowance
above one by zero. [Receipt](evidence.json)
