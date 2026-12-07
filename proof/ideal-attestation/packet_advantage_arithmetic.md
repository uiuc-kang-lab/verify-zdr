# The packet term in the finite application bound

The application proof uses the CryptoVerif bit-secrecy convention of *probability of a correct guess minus probability of a wrong guess*. Suppose the two arms each have positive total weight **W** and the test passes on weights **x** and **y**. On a fair bit the correct and wrong guess weights are **W − x + y** and **W − y + x**, out of **2W**. Their signed probability difference is **(y − x) / W**. Complementing the guess exchanges the two weights. Both orientations are needed. [Application theorem](joint_header_callback_bound.rs) · [CryptoVerif convention](../noise-packets/RECEIPT-HYBRID.md)

The checked arithmetic starts with separate signed probability bounds for the ordinary and complemented drivers. Each driver can use different resource counts and primitive-risk estimates. A finite sum of nonnegative integer coefficients, products and powers of resource counts, and one rational risk per summand represents the outer expression. The verifier proves that componentwise count caps and uniform bounds on each primitive risk upper-bound the whole sum for both drivers. Bounds on primitive probabilities apply at their actual arguments, including the time aliases and lengths. Those bounds are inputs. [Arithmetic proof](packet_advantage_arithmetic.rs)

A product of positive leaf denominators gives an exact common integer scale, including the reciprocal **1 / |hashoutput_t|**. An externally supplied common multiple works as well. Let **N / D** be the resulting resource bound. The proof derives **ε = min(W, ⌊W N / D⌋)** and both signed integer inequalities required by the application theorem. It also proves **ε D ≤ W N** and that incrementing ε would exceed W or violate the rational inequality. The game contributes ε once to the application numerator.

The exact-rational fixtures check 25,350 pairs of candidate signed bounds across positive masses 1 to 13. Of those, 13,900 satisfy both signed premises. A separate polynomial check varies counts and rational risk denominators across 84 assignments. The examples exercise sub-unit floors, bounds above one, and the reciprocal contribution. [Examples](packet_advantage_arithmetic_vectors.py)

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_packet_advantage_arithmetic.py
```
