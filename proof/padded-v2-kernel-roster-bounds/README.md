# Class probability bounds from an original weighted roster

For one initial law or one conditional law at an original history and
action, use the complete ordered original roster of occurrences. Each
occurrence has a unique identity and a nonnegative integer weight. The
population denominator is the positive sum of all original weights.
Different original occurrences can have the same outcome and carry
different weights.

A separate sparse registry assigns at most one complete outcome class to
each labeled occurrence identity. Every admitted label must name an
original occurrence and be its true class, including for a zero-weight
occurrence. An unlabeled occurrence retains its original weight in the
denominator and receives no certified numerator credit. Qualification
establishes both the immutable original law and the truth of the labels.

`draw_normalized` constructs the original finite draw with probability
`weight[i] / original_total` for occurrence `i`. The exact probability of a
class under this draw is its full original class weight divided by the
original total. The certified lower probability uses only the weight of
the labeled occurrences in that class, with the same denominator.
`simultaneous_classes` proves the inequalities for all classes together.
`disjoint_claims` proves that summing over distinct classes counts each
classified occurrence at most once. No statistical assumption enters
these arithmetic results.

`attach_class_pair` uses two independently normalized original rosters
to certify a lower-bound bin. Given distinct completion classes covering
every positive-weight original outcome, `normalized_class_law` derives
that their exact original class masses sum to one. These complete classes
can include outcomes with no certified labels. The roster adapter only
needs a roster on a side that claims positive credit.

`attach_population_pair` derives normalization on both sides from this
coverage and applies the
[partial-kernel coupling theorem](../padded-v2-partial-execution-kernels/README.md)
to the paired complete bins. The actual bins must carry exact original
class probabilities, and positive common bins must carry their correct
aligned authorized views and stop status. The partial coupling preserves
the original marginals and makes only the qualified common submass
available to the all-action graph.

The strict receipt pins the protected roster adapter and its tests for
source identity, alongside the Verus proof inputs. Set `ZDR_VERUS` to the
qualified executable or launcher and `ZDR_VERUS_TOOLS` to the qualified
Verus distribution directory.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-kernel-roster-bounds/check.py
```

[Strict replay receipt](evidence.json)
