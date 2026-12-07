# Exact-fill receipt ordering in the application bound

The application theorem constructs the early client’s trial from every original real-arm roster row. The original and early worlds start with the same row-selected views, registered addresses, empty observer history and protected queue. Both run the original adaptive environment, host, tester and fuel. The early world permits receipt activation once the complete 61,474-byte response is visible, including the interval before the observer’s explicit end probe. [Early receipt semantics](../padded-exact-fill-order/README.md) · [Trial construction and reduction](reduction.rs)

Let `M` be positive roster mass, `K` the cryptographic scale and `H` the roster’s cryptographic cost. Let `E` be the total real-arm row weight on which the original adaptive schedule reaches a fresh registered receipt in that interval. Let `U` be the total alternate-arm row weight outside a certificate of reached single-port supply. For the early world and the single-port ideal world, the difference in the tester’s acceptance probabilities is at most

```text
H / (K × M) + E / M + U / M .
```

The original deployed-to-source joint loss instantiated with this early world **equals** `E`. Each row contributes once, using its original product weight, even when the host schedules multiple receipt attempts. A failed writer can change the public outcome. The ordering term therefore includes those fresh activations even if they produce no private delivery. [Adaptive first-difference theorem](../padded-exact-fill-order/order.rs) · [Original single-port application bound](../padded-simulator-port-bound/README.md)

For a separate deployment model, the theorem adds `R / M`, where `R` is the weight of paired trials whose deployment and early-world histories differ. It uses the original pairing of deployment and source tapes. On each row without an early activation, the original and early model generate identical histories, which gives equal disagreement indicators against any third deployment on that paired trial. The finite sum yields the triangle bound, including when both discrepancies occur on the same row. The deployment trial law still needs to realize the selected exterior marginal. Actual deployment timing, numerical weights and port supply on credited rows require independent evidence. [General deployment theorem](reduction.rs)

Run `python3 -B proof/padded-exact-fill-bound/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS` in the pinned verifier environment. [Checker](check.py) · [Verification receipt](evidence.json)
