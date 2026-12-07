# Replaying a sample of original weighted units

Each residual unit has a unique initial index in the signed plan. At each
draw, select an index in the remaining pool, move the last unit into its
place and shorten the pool by one. The Verus proof checks that each
remaining unit has exactly one index and that this update removes exactly
the selected unit. A passing prefix therefore removes one passing unit per
draw. Under a conditionally uniform choice of the next index, the next
pass probability is the remaining passing count divided by the remaining
pool size.

The Python selector stores only the positions changed by previous draws.
It maps each original residual index back to the signed roster occurrence,
row digest and offset within its weight. Two draws may use the same numeric
index in their respective shrinking pools. Their selected original units
are distinct. Two original occurrences of the same row digest still occupy
different ranges. [Selector](select_units.py) · [Bijection tests](test_select_units.py)

For the uniform-word encoding the signed rank source supplies a byte stream.
With `m > 1` units remaining, consume a big-endian word using the byte width
of `m − 1` plus 16 bytes. For `m = 1` the sole index is zero and consumes no
bytes. If the word range has size `L`, accept words below
`floor(L/m) × m` and return the remainder modulo `m`. Every index has
exactly `floor(L/m)` accepted words. Any rejected word ends that attempt.
The acceptance cutoff depends only on the predetermined pool size.
Independent uniform input bytes produce uniform ranks conditional on
completing the stream. [Word decoder](words.py) · [Strict proof](draws.rs)

A completed campaign still needs a qualified source for the random input,
a fixed plan recorded before the draw, a single attempt, and a sound
classifier on the original sampled units. Digital signatures bind the
transcript to those authorities. The signed release checker replays the
actual ranks and classifications against the original manifest.
[Campaign replay](../padded-v2-serial-release-bound/README.md#post-plan-campaign-replay)

The inverse mapping from each selected unit to its unique original occurrence and offset is also machine checked. [Occurrence mapping proof](../padded-v2-residual-occurrence-map/README.md)
