# Application bound for the single restricted port

For each alternate-arm worker row, the proof constructs the original finite V2 application trial, its ideal port state and the entire paired ideal tape from the selected setup. When `port::supply` holds for the reached bounded schedule, the two full histories agree. Consequently the original first-differing-read witness is absent. This includes the private replies and early stops of that schedule. [Row proof](weighted.rs) · [Port and supply definition](../padded-simulator-port/port.rs)

A certificate can select any subset of the finite rows. On each selected row of positive weight, the certificate must establish supply. The proof counts each row with its actual product weight and keeps all uncertified mass, including rows that may also agree. A complete supply certificate makes the simulator-side loss zero. No per-round union bound or conditioning on a successful handshake is needed.

Let `M > 0` be the common roster mass, `C` the certified mass, `K` the original cryptographic scale, `H` the roster's cryptographic cost and `L` the deployed-to-source joint history loss. For the original environment's Boolean test the acceptance-probability difference is at most

```text
H / (K × M) + L / M + (M − C) / M .
```

The theorem requires supported workers and exact source and ideal exterior marginals, including the initial state and paired coins. It does not infer those marginals or assign a numerical weight to deployment failures. A certificate may use private proof witnesses to establish equality; the restricted port's executable generator still sees only its authorized commands, replies, public memory and allowed coins. [Original application theorem](../padded-joint-schedule/BOUND.md)

Use the pinned boundary and roster exports to replay the strict joined proof. The two semantic controls remove the supply requirement for credited rows and discard positive uncertified weight.

```sh
python3 -B proof/padded-simulator-port-bound/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Verification receipt](evidence.json)
