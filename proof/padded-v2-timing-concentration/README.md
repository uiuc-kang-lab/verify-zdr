# How narrow can the ideal first-response timing distribution be?

The selected x86 records contain two distinct elapsed clock observations
between the final request forward and the first positive response-header
read. A terminal test on a fixed trace accepts when the positive read was
observed by its inclusive elapsed deadline. A stopped trace without such
a read votes zero. The clocks include relay and scheduling delays.
[Native observation and semantics](../padded-admitted-dialogue/README.md#response-timing-on-the-native-profile)

| Fixed test or observation | Elapsed nanoseconds |
| --- | ---: |
| Faster archived run and early deadline `a` | 1,849,044,255 |
| Late deadline `b` | 1,863,017,698 |
| Slower archived run | 1,863,017,699 |
| Maximum band width `b − a` | 13,973,443 |

Suppose at least fraction `p` of the original real mass votes yes at
`a`, and at least fraction `q` votes no at `b`. The latter can include
stops and absent returns. Suppose at most fraction `e` of the original
ideal mass falls outside one closed finite timing interval of width at
most `b − a`. Count absent ideal returns as outside the interval. Then
one of these two fixed tests has an absolute acceptance gap of at least

```text
max(0, min(p, q) − e).
```

If the interval starts after `a`, at most `e` of ideal runs can accept
early. Otherwise the whole interval ends by `b`, and at most `e` of
ideal runs can vote no there. This argument works with different real
and ideal population sizes and includes their entire masses. The test
used to witness the gap is fixed for the pair of laws. Its execution
requires only the permitted time observation.

As an example, give the two archived real times equal weight in a
hypothetical real law. If 90% of an ideal law fits in a band of this
width, at least one deadline distinguishes with gap at least 2/5.
A band one nanosecond wider can contain both observed times. An ideal
law copying both times with equal weights then has identical elapsed
observations.

On a two-time support, every Boolean test of the elapsed observation has
gap at most the absolute difference between the real and ideal fast-time
probabilities. The early deadline attains that value. If hidden cases
require different fast-time probabilities at the same permitted public
view, one public mixture must serve them all. For example, given a
qualified fast probability from 1/5 through 3/5, the public ideal can
choose the fast time with probability 2/5. Every hidden case then has a
timing-only gap at most 1/5. If both extreme cases occur, any public ideal
has gap at least 1/5 for one of them.
[Public timing mixture](../padded-v2-public-timing-mixture/README.md)

Both captures used the same test prompt and token budget. They identify
the thresholds. The fast-return probabilities across hidden inputs, the
original deployed weights and the ideal concentration probability require
separate evidence.

```sh
python3 -B proof/padded-v2-timing-concentration/witness.py
python3 -B proof/padded-v2-timing-concentration/witness.py --fast-lower 1/2 --late-lower 1/2 --outside-upper 1/10
```

The first command checks the archived receipt and its input digests and
returns only the observations and thresholds. The second evaluates the
three stated assumptions. To use a positive gap as a lower bound on
application advantage, the observer, clock, stops and fixed trace scoring
must describe the same lawful terminal test in both original experiments.
For a read that changes the subsequent trace, the response law must
instead be qualified for that action.
[Action-conditioned deadline support](../padded-v2-deadline-interval-support/README.md)

The strict checker compiles the original measured deadline source together
with the concentration theorem. The lower bound uses the original weighted
vote and is preserved at a candidate returned by its deadline scan. Run
`python3 -B proof/padded-v2-timing-concentration/check.py` in the proof
toolchain environment to replay the theorem, two negative controls, the
archived input checks and the witness tests.
[Measured-score theorem](concentration.rs) · [Replay receipt](evidence.json)
