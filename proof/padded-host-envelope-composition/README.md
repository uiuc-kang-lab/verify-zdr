# Compose the V2 host envelopes with the packet fee

The stopped application proof compares deployment real with packet real, packet real with packet ideal, and packet ideal with deployment ideal. The original worker hybrid bounds the middle comparison using the stopped scores of the same tested packet driver on its original roster. For roster mass \(M\), primitive price precision \(d\), and the original fee \(Q\), the two normalized packet scores differ by at most \(Q/(dM)\). The outer composition consumes that proved inequality and does not supply bounds for the selected cryptographic challenges. [Original packet score and fee](../padded-sensitive-worker-cost/sensitive.rs) · [Original exterior comparison](../padded-raw-exterior/README.md)

Each outer arm uses its own conditional system envelope. Its positive total mass equals the weighted setup mass times the number of system tapes. Its retained mass uses the same setup mass times the product of the guaranteed agreeing counts. This preserves the full weights of early stops and supports different setup masses, ticket widths and horizons in the two arms. The theorem evaluates one common host rule and terminal test. Both outer packet ballot rates must exactly reproduce the tested packet roster's corresponding ballot rates using that rule, tape law and test. The proof checks these equalities by cross-multiplication. [Outer ballot construction](composition.rs) · [Common host envelope](../padded-common-host-envelope/README.md)

Let \(A,B\) be the total masses of the outer comparisons and \(S,T\) their retained masses. With the required packet marginals, the absolute difference between deployment acceptance probabilities is at most

\[
\frac{Q}{d M} + \frac{A-S}{A} + \frac{B-T}{B}.
\]

The theorem proves both signed inequalities over the denominator \(dMAB\).
Each outer term accounts for that arm's first-difference allowance. The
application proof calls the weighted theorem with partial successor coverage
for each arm. The numerical fixture uses distinct outer masses of 10 and 12
and a packet roster mass of 6. Its gap attains the sum of all three terms.
[Application theorem and fixture](composition.rs) · [Partial successor coverage](../padded-supported-reply-envelope/README.md)

Applying the bound to the selected native release still requires justified conditional system marginals and retained counts at supported cuts, linkage of those packet marginals to the original scored game, and resource-qualified primitive fees. The bridge adds no host action frequencies or numerical security claim. Use the fee for the same proved middle comparison to avoid omitting or charging an existing term twice.

Replay with the pinned Verus environment.

~~~sh
python3 -B proof/padded-host-envelope-composition/check.py
~~~

The replay checks the host envelope and arithmetic together and checks current inputs against the original packet receipt. It rejects mutations that omit either outer cost or substitute an outer mass for the packet roster denominator. [Checker](check.py) · [Strict receipt](evidence.json)
