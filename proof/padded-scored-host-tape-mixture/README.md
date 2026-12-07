# Average scored V2 bounds over the original host tape law

The scored driver can run with a fixed original host tape. A conditional
real and ideal comparison for that tape may have different ballot
denominators. Refine each arm to its own constant denominator using exact
positive integer factors. Each tape retains its one original weight in
both arms. No condition on how frequently the strategy chooses particular
actions enters the calculation. [Exact rescaling and averaging](mixture.rs)

For common conditional denominators `A` and `B`, total original tape mass
`W > 0`, and allowance precision `d > 0`, the aggregate ballot denominators
are `A W` and `B W`. If each positive tape has two-sided conditional
advantage at most its certified allowance divided by `d`, the aggregate
advantage is at most the original weighted average of those allowances
divided by `d`. Zero-weight rows require no fixed-tape certificate.

The fixed-tape instances must realize the real and ideal laws conditional
on their original host tapes. This arithmetic supplies no native
marginals, auxiliary observations or primitive prices. It applies to
the same adaptive host evaluated separately on each authorized tape.
[Fixed-tape scored comparison](../padded-auxiliary-scored-application/README.md)

Replay with the pinned verifier.

```sh
python3.11 -B proof/padded-scored-host-tape-mixture/check.py
```

The control rejects omitting the original tape weight from one arm.
[Checker](check.py) · [Strict receipt](evidence.json)
