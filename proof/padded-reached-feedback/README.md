# Reached monitor observations before the next raw choice

The environment and host can now react to side observations during the stopped application. The environment sees its usual full history, the side records of completed rounds and the batch reached before its current decision. If it continues, the host sees the public history, the same records and batch, and the additional batch reached between the two callbacks. The host receives the environment’s public signal. Its inputs exclude private replies, saved state and honest memory values. [Observer and decision theorem](feedback.rs)

Each completed round stores four ordered batches. They occur before the environment callback, between the environment and host callbacks, during the selected operation before its return, and after that return. The raw history retains the return bytes, signal and private replies in their original round. The next decision sees the completed record. Sensor functions are fixed within a trial, so looking back at the same prefix preserves the same observation without resampling. An environment stop retains the final before-environment batch and makes no host callback. A fuel cut adds no batch from an unused next round. The final voter sees the original byte history, the completed records and the original replayed saved state and inbox. [Cut and shared scorer](feedback.rs) · [Stopped source executor](../padded-raw-history/experiment.rs)

The side channel contains clock readings, instruction locations and thread selections from the original client access monitor, memory access locations with direction and width, allocation or occupancy counts, execution or traffic budgets, and availability. It has no constructor for application bytes, memory contents or private diagnostic values. A present empty batch records that no event was observed at that cut. A missing batch makes the cut unsupported. On an unsupported source row the theorem retains the supplied actual exterior decision. [Monitor schema](../client-access-monitor/monitor.rs) · [Observation boundary](../../assurance/security-experiment.md#exact-observation-boundary)

For a concrete ordered record stream, `future` proves that the environment cannot distinguish changes after its current before-environment segment. The host additionally needs agreement of the segment between callbacks. Neither needs the operation, return, or any later record to make its current choice. The checked example holds the raw history fixed: an availability observation can stop the environment, and a thread selection between callbacks can switch the host from finishing a ticket to receiving on it. [Prefix and adaptive decision proofs](feedback.rs)

The application theorem uses one shared observer and a single packet sensor for the crypto tester on both arms. Each source arm can supply a distinct sensor on each weighted witness. It runs the source with that sensor from the first choice onward. The proof recovers the original finite roster margins and prices the actual feedback-aware tester. The normalized bound is

```text
sum(worker caps) / primitive denominator
    + real weight of missing or differing reached cuts / real arm weight
    + ideal weight of missing or differing reached cuts / ideal arm weight.
```

Available cuts agree only when their canonical byte histories, private rows, stopping flags, ordered side records and consulted terminal batches agree. This reuses the byte-cut theorem for saved-state and inbox equality. It makes no assumption that source and packet sensors have identical distributions. The bound is conditional on the supplied packet sensor and the source kernels. An application using random packet sensor setup must price and integrate that setup law. [Application join](feedback.rs) · [Canonical byte cuts](../padded-raw-byte-cuts/README.md)

A deployment must identify each supplied segment with the fixed projection of its actual execution, including the ordering of records relative to callbacks and returned bytes. A numeric field is not evidence of an authorized physical observation. No environment or host callback occurs inside a single underlying raw operation in this experiment. A target that can intervene during that operation needs a finer sequence of reached decisions. Native time, access probabilities, and numerical primitive caps remain external inputs.

## Reproduce

In the qualified Rust 1.100.0 and Verus environment, run

```sh
python3.11 -B proof/padded-reached-feedback/check.py > /tmp/reached-feedback.json
```

The checker stages the original schedule/access event type, rebuilds the strict native imports, and tests changes to the host’s between-callback information, completed record order, unsupported source ballot and ideal exterior cost. [Checker](check.py) · [Receipt](evidence.json)
