# Check the complete V2 marginals by outcome

For each conditional arm, collect the distinct complete outcomes of that
arm and the corresponding projection of its proposed joint table. Sum
the original weights at each outcome. The verifier checks that these
outcome weights agree after cross multiplication by the two original
totals. Both tables must be covered by the comparison domain. Duplicate
table rows are counted with their full multiplicity.
[Weighted histogram proof](histogram.rs)

The theorem derives equality of normalized expectations for every test
of the complete outcome, including its successor and observation. The
joint-column result supplies the exact marginal premise consumed by the
ticket normalization theorem. This gives a finite pointwise check for
that premise. Applying it to deployment still requires the original
conditional tables and their justified complete outcomes.
[Ticket normalization](../padded-weighted-conditional-tickets/README.md)

Replay with the pinned verifier.

```sh
python3.11 -B proof/padded-pointwise-marginals/check.py
```

The negative control allows a duplicate comparison key and is rejected.
[Checker](check.py) · [Strict receipt](evidence.json)
