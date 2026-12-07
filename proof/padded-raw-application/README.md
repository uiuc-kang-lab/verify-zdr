# Raw-observation application bound for a finite enrollment law

The middle games use the original weighted enrollment rows. Both run the same byte-aware observer, geometry policy, packet driver, initial state and fuel. Each row constructs the corresponding arm’s original channel sequence. The original adaptive tester chooses its request and response operands from its reached events. The numerical premise prices precisely this driver on those operands. [Construction and application theorem](join.rs) · [Raw driver](../padded-raw-return-driver/driver.rs) · [Roster score](../padded-interleaved-roster/hybrid.rs)

Either source arm can assign its own conditional law of witnesses to each row. This law can describe different raw streams, returned bytes, scheduling, EOF, failures, private histories and unresolved votes. Each positive-weight roster row must receive the same total conditional multiplicity within its arm. The normalization can differ between arms. The source can depend on the row as well as the additional witness. The proof multiplies the two weights explicitly, verifies the resulting arm masses and recovers the original roster scores as the two packet marginals. It supplies the shared raw observer and configuration to both source evaluators. [Finite-law construction](join.rs) · [Source executor](../padded-raw-history/experiment.rs)

Let **A** and **B** be the two positive arm weights. Let **EL** and **ER** be the respective weighted counts where a source or packet witness is missing, or their complete typed histories or stopping flags differ. A sticky packet problem makes its cut unavailable. An unresolved source witness retains its supplied actual vote. When both cuts agree the ballots agree because both use the same scorer on the same history, saved state and private inbox. A charged row costs at most one on its arm. The exterior comparison uses the historical `Vec<u8>`-valued cuts directly. The observer sees their byte-sequence projections. Equal projected bytes can still incur a conservative cut-difference charge when equality of the original vectors is unavailable. The bound makes no allocator-independence assumption.

For the original primitive denominator **d** and worker caps, the normalized bound is

```text
|Pr[source real accepts] − Pr[source ideal accepts]|
    ≤ sum(caps)/d + EL/A + ER/B.
```

The checked theorem uses integer cross-products. It retains both costs even when only one arm agrees with its packet run. A native deployment must substantiate its own conditional source marginals, actual decisions on unsupported rows, primitive caps, and the weights of missing or different stopped cuts. Arbitrarily hostile raw returns can make those costs large. The theorem supplies no timing model or numerical security claim. [Raw exterior comparison](../padded-raw-exterior/exterior.rs)

## Reproduce

Run in the qualified Rust and Verus environment.

```sh
python3.11 -B proof/padded-raw-application/check.py > /tmp/raw-application.json
```

The checker rebuilds the strict source graph and imports. Its controls alter a conditional weight, substitute real channels on the other arm, keep a packet cut after a sticky problem, and omit the ideal exterior cost. [Checker](check.py) · [Verification receipt](evidence.json)
