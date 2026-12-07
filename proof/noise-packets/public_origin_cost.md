# Work done by the public ciphertext-origin filter

Let **N** be the number of calls on the scheduler’s application query tape and **B** the sum of the incoming ciphertext lengths used by the public origin filter. Over that tape, the filter visits at most **N²** earlier rows and compares at most **N × B** pairs of ciphertext bytes. Both bounds hold for interleaved contexts, repeated equal sends, crossed ciphertexts and failed authentication. The filter runs before the backend receives the ciphertext. [Aggregate proof](public_origin_cost.rs) · [Checked evidence](public_origin_cost_evidence.json)

For a receive at zero-based position *i*, the original `predicts` loop visits exactly *i* rows, including rows after it has classified the origin as ambiguous. A row with no emission, a different direction, or a different context skips the byte comparison. On an eligible row, unequal lengths cost zero byte pairs. Equal lengths cost one pair for each position through the first mismatch, or the whole length if all positions match. Each row costs at most the incoming ciphertext length. Other application calls cost zero visits and zero byte comparisons. Rejected commands that never reach the backend also skip the scan. [Public filter](public_origin.rs) · [Comparison proof](public_origin_cost_bytes.rs)

The checker inserts ghost counters in the existing loops. The metered implementation comes from the production `policy::same_bytes` body and retains both early returns. Its ordinary entry point discards the ghost result. The scanner retains its address short circuit, increments its visit counter once per row, and adds the count returned by the actual eligible comparison. Each forwarded application call adds the resulting charge to its `FlightHistory` before invoking the backend. The verified scheduler exposes their exact cumulative total and the two upper bounds. [Source instrumentation and replay](check_public_origin_cost.py)

These bounds cover row visits and byte-pair comparisons in prediction. Constructing or cloning retained ciphertexts, allocation, scheduler dispatch, cryptography, transport, native instructions and elapsed time have separate costs. The counts use mathematical integers in erased proof state.

```bash
source scripts/env.sh
python proof/noise-packets/check_public_origin_cost.py > /tmp/zdr-public-origin-cost.json
cmp /tmp/zdr-public-origin-cost.json proof/noise-packets/public_origin_cost_evidence.json
```
