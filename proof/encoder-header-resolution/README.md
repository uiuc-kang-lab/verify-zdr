# Which request headers can two coarsened encoder addresses predict?

An honest environment draws one of 8,192 equiprobable choices after the common accepted prefix. Choice i gives a prompt of 223 + i bytes and a ciphertext length of 256 + i. On this menu the selected native encoder always reaches the same 16-byte terminal store. If its prefix store starts at A, the terminal store starts at A + 215 + i. The measurement supplies the two start addresses rounded down to granularity G and the terminal instruction site and width. The table assumes a fixed 16-byte-aligned A independent of i and a known A modulo G. The prefix address granule is therefore common across the choices. [Selected native stores](../native-encoder-access/README.md) · [Private menu](../request-header-source-view/README.md)

| Granularity G | Distinct releases | Correct third bytes at A mod G = 0 | Correct full headers at A mod G = 0 | Third-byte range over aligned residues |
| --- | ---: | ---: | ---: | ---: |
| Exact byte | 8,192 | 8,192 | 8,192 | 8,192 |
| 64 bytes | 129 | 7,479 | 129 | 7,417–7,975 |
| 4,096 bytes | 3 | 727 | 3 | 519–768 |

All counts have denominator 8,192. The first two header bytes are constant. For example, at page alignment the coarse tail falls into three pages. Choosing the most common third byte in each page gives 727 correct choices. The best full-header prediction succeeds once for each page. The receipt records the complete table scores for all 261 granularity and alignment combinations. [Calibrated scores](evidence.json)

## Optimality

Group the private choices by the observed prefix and tail granules. Within a group any fixed public strategy can choose just one header. Its third-byte score is at most the frequency of the most common third byte. Its full-header score is at most one because all ciphertext lengths differ. Both bounds are attained by the same strategy. Choose a most frequent third byte and publish the complete header of one supported choice with that byte. A mixture over independent strategy coins has the same upper bounds by averaging. The verified theorem gives the sum of row maxima for arbitrary finite nonnegative integer weights and a decision table attaining that sum. [Finite proof](resolution.rs)

For a base residue r, the observed difference q of tail and prefix granule numbers restricts i to the half-open interval [qG − r − 215, (q + 1)G − r − 215). Intersect it with [0, 8192) and with each third-byte group [256d, 256(d + 1)). The integer proof verifies the membership and cardinality formulas. The checker compares this calculation against a second enumeration that builds both absolute addresses and the original four wire bytes for each private choice. It checks all reached groups, their multiplicities, the chosen full word and its actual scores. It also runs the preceding article’s original compiled address decoder on eleven synthetic boundary observations. [Interval and absolute-address calculations](calibration.py) · [Replay](check.py)

These are conditional optima for the specified observation. To apply them, the simulator must receive the addressed projection from this completed encoder by the nominated publication cut. Events at the receiving relay, an earlier stop, secret-dependent allocation addresses, changes in the distribution of choices, timing and additional authorized signals require the corresponding execution law. The page and line examples use the start locations of two architectural writes. An observer that also sees every touched page or line, separate store lanes, or all earlier accesses has a different information set. The same-owner receipt observer additionally checks the terminal count on the stopped execution. No release rate or deployment security parameter is assigned. [Security experiment](../../assurance/security-experiment.md#exact-observation-boundary)

Run with the repository’s pinned Verus toolchain. A sparse proof checkout may pass `--root` pointing at the full selected source tree.

```sh
source scripts/env.sh
python3 -B proof/encoder-header-resolution/check.py --verus "$ZDR_VERUS"
```
