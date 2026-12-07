# Public fragment returns in the stopped packet application

The packet experiment can now report a physical receive whose bytes come from the common public relay. The selection rule sees earlier public rows, the requested ticket, its physical cut and the current public geometry input. A submission can contain locally chosen bytes and bytes from earlier disclosed physical returns. Each route retains its own FIFO, including previously accepted bytes that have yet to be returned. The route includes the enrolled application address, connection, epoch and direction. Ordinary operations use the existing held-action driver. [Packet transitions](driver.rs) · [Ordinary source driver](../padded-raw-ordinary/ordinary.rs)

The physical cursor advances by the actual return length. The protected ticket advances only on a return that agrees with its frame and original geometry. A mismatch remains visible, closes logical eligibility and leaves the application queue and private actor unchanged. Later public polls can continue on that route, other routes can progress, and the observer can stop after any reached row. A finish on the faulted ticket spends a turn without delivering a completion. The driver records physical-row work, the supplied relay-policy work and the cost of an empty finish consultation. The packet fee still requires valid prices for the induced testers. [Receive and retirement theorems](bridge.rs) · [Historical ticket semantics](../padded-original-demand/demand.rs)

The independent source evaluator reads a tagged physical return after the observer has chosen its action. For a positive return, the FIFO theorem uses the actual accepted-write batch, the actual read batch, earlier disclosure indices and the unconsumed prefix already held on the route. It derives the returned bytes and remaining FIFO on both sides. The resulting steps agree even when the protected frame differs. Native application and post-fault correspondence preserve the full physical bytes and leave private delivery unchanged. The finite-run theorem applies to adaptive stops and interleaved addresses. [FIFO correspondence](bridge.rs) · [Source evaluator and finite-run theorem](source.rs)

The application bound runs the original packet channels on both arms and retains the enrollment weights and conditional source laws. The source arms may have different positive denominators. Each unresolved, different or vote-disagreeing row contributes at most its original weight. A covered finite run incurs zero exterior loss, including a run containing a certified mismatch followed by further public returns. The checker stages the fee theorem as a child of the original application module so it can call the existing finite-law lemmas directly. [Application theorem](fee.rs) · [Original weighting](../padded-raw-application/join.rs)

The caller supplies the installed lifetime mapping, actual public disclosures, lawful geometry inputs and evidence relating the source callbacks to each native operation. The archive in this construction contains bytes already returned in recorded public rows. Submission and read batches in a positive certificate occur in that order on the selected FIFO. Other timing, independent side observations, compute costs and empirical return laws require deployment evidence. Invalid geometry, routing mismatches and missing observations retain an explicit terminal vote in the comparison.

Run the checker with the pinned Verus environment.

```sh
python3 -B proof/padded-public-fragment-driver/check.py
```

[Strict checker](check.py) · [Verification receipt](evidence.json)
