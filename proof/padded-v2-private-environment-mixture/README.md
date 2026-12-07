# Randomized private environments for one installed V2 simulator

Fix the private environment's original random tape before running a
conditional trial. The curried callbacks still consult the reached full
private history. The terminal callback still sees its original saved
state and inbox. The host uses the same installed program and seed
on the public history and authorized signal. Only the environment
callbacks receive the private tape.
[Actual stopped comparison](mixture.rs)
· [Original installed session](../padded-raw-common-simulator/common.rs)

The source ballot is the existing alternate packet driver's
`hybrid::vote` on its original channels. The simulated ballot is the
original `common::session` on the same qualified trial. The per-trial
proof invokes `common::fresh_session` and bounds both ballot directions
by the actual original first discrepancy. It then sums that bound over
the conditional original roster.

## Original law

The joint version partitions the original weighted occurrences by their
private tape. Reassembling the conditional rows must give the exact
original multiset of tape, trial and weight. This preserves repeated
rows, unequal weights and zero-weight rows. If the deterministic
comparison has a common bound under each original conditional law,
the randomized comparison has the same bound under the full original
law. The denominator includes the original mass of every conditional
block. The conditional setup and seed weights may differ when the original
joint law has that dependence.

For a genuinely independent product, the component law for each
private tape is constructed from its original weight, the original
resource law and the unchanged installed seed law. The proof preserves
every weighted seed statistic within each component up to its exact
original scale. The product corollary requires equality with the
actual original joint law. Different conditional seed laws require
a deterministic guarantee under each of those actual laws.

## Signed reassembly

The two-arm theorem accepts separately normalized original Boolean
rosters on each private tape, including different positive conditional
totals. It scores the installed arm through the actual `common::session`.
The original private tape law is common to both arms. The theorem
averages the directed lower and upper endpoints separately using those
original tape weights. It accepts signed intervals, certified symmetric
scalar allowances, and full `[-1,1]` allowances for unsupported
components. Both original conditional vote laws remain necessary even
where the allowance is full.
[Signed reassembly](directed.rs)

A universal deterministic hypothesis for the same installation and all
admitted original conditional environments therefore covers any
qualified randomized family supported by those environments. The
proof keeps the same program, seed law, and response rule across
components. Deployment use requires independent qualification of the
original tape and resource measures, the tape interpretation of the
actual adaptive environment, and the conditional ballot and allowance
correspondence.

## Replay

Use the pinned Verus launcher and the authenticated boundary and roster
exports of the original public response proof. Set `ZDR_VERUS` and
`ZDR_VERUS_TOOLS` to the selected launcher and tools directory.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-private-environment-mixture/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The replay compiles with one worker under strict mode and checks
mutations that change the host, drop a joint conditional block or
change original weights. It also pins and reruns the independent
calculator's exact arithmetic tests.
[Pricing calculator](../padded-v2-private-environment-pricing/README.md)
· [Receipt](evidence.json)
