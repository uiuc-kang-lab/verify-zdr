# Starting a stopped application at the first exhausted retry

The executable driver calls the stock bounded byte-word selector for each context and, after a context succeeds, for its key coordinate. It stops at the first exhausted coordinate. The returned report identifies its worker and side, the number of attempts consumed for each reached coordinate, and whether that coordinate succeeded. It contains no rank bytes, keys or future worker entries. Zero attempts exhaust a coordinate immediately. [Checked driver](exhaustion.rs) · [Original bounded selector](../padded-retry-selector/selector.rs)

The application constructor receives the returned report and installs the original registered actor state, including clean mailboxes and an empty public history and work ledger. The real base is fixed before selection. The ideal base uses the original initial network state and supplied initial port. The stopped environment, public host and full-history voter are the same ones used by the mixed application. The continuation may use the reached report to choose its backend and permitted continuation coins. A concrete constructor retains the diagnostic in its backend and uses a fixed continuation tape. Keeping a diagnostic internally does not itself publish it. [Constructor and vote](failed.rs) · [Original stopped experiment](../padded-mixed-wait-application/README.md)

Changing any unused word after an earlier successful attempt, the entire key tape of a worker whose context exhausted, or later workers’ words preserves the report. Consequently both constructors, both complete stopped histories and both votes are unchanged. Exhaustion observes the length of the failed coordinate’s configured attempt block. Adding an attempt to that block can legitimately change its outcome.

## Full-population bound

The proof reuses the original bounded-retry tally. Its cumulative failure flag holds precisely on complete tapes for which the driver reaches an exhaustion report. Successful copies, the denominator and failure multiplicities stay those of the original uniform complete-tape law, including all unused suffixes. The confirmed mixed application’s failed-tape term now counts only actual first-exhaustion cases where the two resulting stopped votes differ. If both deployments stop immediately before their first application round, their common empty-history vote makes this term zero. [Application corollary](application.rs) · [Original retry proof](../padded-retry-application/retry.rs)

The model describes startup selection before a fresh application experiment. A deployment that interacts before entropy selection finishes, publishes retry-dependent timing or emits an error after exhaustion must bind its actual behavior to a corresponding reached-report continuation. The two continuations may differ. The proof does not infer their behavior from the selector or assume that either deployment uses the immediate-stop policy. Instantiating the complete tape law still requires the established encoding and an appropriate deployment entropy law.

## Reproduce

Use the pinned native Rust and Verus environment. The checker rebuilds the canonical mixed application and its native exports, compiles the joined proof, executes eight native selector cases and checks six semantic mutations. [Checker](check.py) · [Native cases](native.rs) · [Receipt](evidence.json) · [Toolchain setup](../padded-rank-joint-law/README.md#reproduce)

```sh
source scripts/env.sh
python3 -B proof/padded-causal-exhaustion/check.py > /tmp/causal-exhaustion.json
```
