# The application bound with the concrete first-read loss

For a finite population of worker rows, `bound::application` bounds the difference between the deployed and ideal acceptance counts for the same joint environment, public host and final test. The ideal world runs the restricted responder and the protected addressed return queue from [the network proof](NETWORK-IDEAL.md). The computational middle term uses the padded roster’s [actual row weights](POPULATION.md).

Let `M` be the worker population’s positive mass and `k` the existing two-start proof scale. The theorem proves that both exterior populations have mass `M` and that the absolute difference of their acceptance counts, multiplied by `k`, is at most

```text
worker cryptographic cost
  + k × (deployed-to-source joint loss + weight of rows with a differing ideal read).
```

Dividing by `k × M` gives the corresponding acceptance-probability bound. The two exterior terms have distinct meanings.

- The deployed term compares complete joint histories against the real padded source under the selected coupling. It still includes deployment and private-delivery discrepancies.
- For each alternate source row, the ideal term inspects the first differing addressed read under the coupled ideal initialization and tape. The witness includes its position, query and both answers. The proof shows that projecting, reversing and aggregating the paired trials preserves exactly the original loss and that each mismatching row is charged its own weight. A read to a missing worker on an empty roster illustrates a nonzero charge: a generator that answers zero budget instead produces loss one on the single unit-weight row. The [public reader](../padded-simulator-reader/README.md) answers this query correctly for any fallback and confines the first discrepancy to a delegated read.

The theorem requires the workers’ cryptographic premises and the exact marginals of the paired exterior populations, including initial state, host, environment, test and tape. The setup maps may correlate an ideal tape with its coupled source row. For a concrete security claim, the resulting ideal marginal must be that of the legal generator and restricted responder with their prescribed initialization and coins. Constructing these couplings and estimating the three terms for the deployment remain open.

Run `python3 proof/padded-joint-schedule/bound-check.py BOUNDARY_EXPORTS ROSTER_EXPORTS` in the pinned verifier environment. The [receipt](bound-evidence.json) records the strict verification and rejected changes.
