# Fresh host consultations in the original serial V2 simulator

The executable selector invokes one fixed adaptive host on a fresh public
turn and returns exactly the action selected by the original
`ordinary::choice`. The callback receives the borrowed original public
history and the current authorized signal. A held turn returns its
original action without another host call. A stopped or exhausted cut
returns no action. The callback may update its implementation state as
long as it continues to represent the fixed host program. The original
private input and internal environment state appear only in erased proof
arguments. [Selector and contract](consult.rs) · [Original host cut](../padded-raw-ordinary/ordinary.rs)

For every original finite execution, let the available ticks be the
remaining input tape length, less one when an action is already held.
A fault or exhausted tape has zero available ticks. At every actual
simulator step the available ticks after the step plus the number of
fresh host calls at that step are at most the available ticks before it.
A fresh send that begins holding an action spends its tick immediately.
Publishing that action later consumes the original tape entry. A
successful physical receive or finish consumes its tick, and a fault
ends further calls. The proof follows the original transitions,
including those returning no bytes. [Original transition](../padded-raw-common-simulator/common.rs) · [Run bound](consult.rs)

Consequently the host receives at most the smaller of the fuel and the
initial available tick count in calls during the run. This bound holds
for every allowed adaptive host satisfying the callback contract,
regardless of its action probabilities or the private environment's
choice of signal. The mode adapter still has to identify the actual cut,
supply the authentic held action or authorized signal, and expose the
correct reached public history. Charging the callback's own execution
requires a cost bound on the fixed host. Deployment timing and the
resources consumed inside other callbacks remain separate premises.
[Public history projection](../padded-v2-public-history-cost/README.md)

## Verification

With the authenticated boundary and roster exports and the qualified
Verus launcher and tools directory selected, use the following command.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-serial-host-consult/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker compiles the joined graph with one verification worker and
tests mutations affecting held actions, callback invocation, public
signals, and tick accounting. [Strict receipt](evidence.json)
