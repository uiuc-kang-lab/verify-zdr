# Joint continuation credit after a matched V2 response

The comparison uses the original source, stopped ballots, installed
response rule, seed, channels and fuel. A qualified response row gives
the first reached response decision after an agreed prefix, with its
actual preparation bit. A wrong decision is the original first control
discrepancy at that cut. A matching decision advances through the
source and simulator's actual matched successors. The remaining
comparison starts there, advances the cut by one, and uses exactly the
original fuel left. If that comparison finds a discrepancy, it is the
original first discrepancy. A row classified as globally clean supplies
a separate certificate of no original discrepancy. Unresolved rows
retain their full original charge.
[Original risk](../padded-v2-response-risk/risk.rs) · [Successor proof](continuation.rs)

An original occurrence may carry a Boolean certificate of a clean
remainder. Only qualified matched response occurrences can use it.
On those occurrences the certificate proves that the comparison
starting from the actual successor finds no discrepancy. All other
matched occurrences can remain unresolved. Define the weighted masses

- `W` as wrong responses, including false positives and false negatives.
- `U` as unresolved original rows.
- `M` as matching qualified response rows.
- `C` as matched rows with a certified clean remainder.
- `L` as the exact joint mass of matched response and later first discrepancy.

The theorem proves `L ≤ M−C`. The exact first-discrepancy mass is
`W+L` plus the actual discrepancy mass on unresolved rows, which lies
between zero and `U`. The two original stopped acceptance weights
therefore differ in either direction by at most `W+U+M−C`. Dividing by
the positive original population weight gives a probability allowance.
The sum counts original occurrences with their original weights,
including repeated and zero-weight entries. It requires no independence
between matching the response and agreement in the remainder.

`bridge.rs` also proves composition on each host tape. A reviewed real
to ideal bound, a qualified transfer from that ideal to the alternate
comparison, and the installed simulator allowance are added and
clipped at one. An unsupported tape has the full bound of one. Both
signs of the bound survive the original weighted host mixture.
[Per-tape composition](bridge.rs)

Deployment use requires original trial weights and independently
qualified classifications, reached prefix, routing, and remainder
certificates. The exact stopped ballot and reference-to-alternate
correspondence must apply to the same observations and deployment
scope. This article supplies no hardware probabilities.

## Replay

Use the pinned Verus launcher and the authenticated boundary and roster
exports for the original response risk article.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-response-continuation/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker authenticates the original graph and compiles both new
modules under strict mode with one verifier worker. It also pins and
runs the continuation pricing tests.
[Pricing calculator](../padded-v2-response-continuation-pricing/README.md)
· [Receipt](evidence.json)
