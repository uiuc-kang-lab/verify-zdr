# Candidate-word costs in the stopped dispatch application

A candidate-word visit is one call to the bounded selector on a candidate little-endian word. A successful context or coordinate costs its first accepted index plus one. An exhausted coordinate costs its supplied number of candidates, including zero. The selector visits a worker’s key candidates only after its context succeeds. The comparison here is with an eager pass that already stops at the first exhausted worker. [Stock selector](../padded-retry-selector/selector.rs) · [Executable attempt reports](../padded-causal-exhaustion/exhaustion.rs)

On each full retry tape, the original dynamic dispatcher determines the highest address it needs before it stops. The lazy bank selects through that address or through the first exhausted worker, whichever it reaches first. It caches every result. The `physical_words` theorem equates the lazy cost to the sum of the original executable attempt reports on that prefix. This identifies the operations in the stock selector without requiring an extra scan at runtime. A stop before the first in-range lookup costs zero candidate visits. For tapes with the configured attempt lengths, `budget` bounds visits by the sum of the context and coordinate attempt limits for the **examined** workers. The exact cost can be smaller when a word succeeds early or a context fails. [Resource theorem](selection.rs) · [Native cursor and stopped-state equality](../padded-lazy-dispatch-bank/lazy.rs)

The `application` theorem uses the original setup weights, participant coin laws, complete successful and exhausted tape populations, and common denominator. It proves that the eager word total equals the deferred word total plus the weighted visits saved. A setup stopped before the application contributes zero to all three columns. The original real and ideal vote comparison and its primitive-security fee apply to the same population. Dividing each work numerator by the positive total population gives its mean per trial. Individual saved counts can be zero. [Application join](selection.rs) · [Original application](../padded-dynamic-dispatch-population/population.rs)

The work columns price selection when executing the all-tape ideal candidate. The primitive challenge tester receives selected rows for its simulated other workers. Its handshake setup, traffic seals, observer replay, callback work and numerical primitive assumptions keep their existing accounting. Unused tape slots retain their original probability mass. Generating or storing a tape up front can have its own cost. These theorems give no deployment time, entropy-device read count, per-word CPU bound or timing leakage permission. [Primitive tester boundary](../padded-interleaved-primitive-work/README.md) · [All-tape controller](../padded-all-tape-controller/README.md)

## Reproduce

With the qualified Rust 1.100.0 and Verus environment configured, run

```sh
python3.11 -B proof/padded-lazy-selection-cost/check.py > /tmp/selection-cost.json
```

The checker rebuilds the strict native exports and joined source. Four semantic controls change the accepted-word count, charge a key after context exhaustion, charge unrequested rows, and bill a stopped setup. [Checker](check.py) · [Receipt](evidence.json)
