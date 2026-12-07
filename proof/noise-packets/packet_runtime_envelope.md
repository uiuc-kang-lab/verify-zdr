# Runtime arguments in the packet secrecy expression

The checked CryptoVerif bound uses 35 runtime aliases in its primitive calls. This calculator derives a uniform upper bound for every alias using the public query limits and intervals for operation costs in a common unit. The `time` input covers the entire adversary, including the costs of computing public decisions and obtaining any authorized evidence. The other inputs keep the exact operation, game number and symbolic size from the printed bound. Applying these intervals to a particular implementation requires evidence for every size and history admitted by the resource limits. [Selected packet game and probability calculator](packet_advantage_bound.md)

The expanded aliases contain 1,809 summands and 72 distinct resource coefficients. For every coefficient, Verus checks its original printed expression against the calculator's polynomial and proves its monotonicity in the nonnegative counts. Counts can occur as products, squares and fourth-degree monomials. Twelve aliases contain negative constant offsets. For example, `#c_init2resp_recv - 1` is negative when that channel is unused. If the largest coefficient is negative, multiplying it by the *lower* cost yields a safe upper bound. A positive coefficient uses the upper cost. The proof also covers sums, maximums of alternative computations, the message replication count inside a maximum, and real-valued intervals. Fourteen aliases have two equal presentations in the prover output. The calculator uses their expanded right-hand side, counting the adversary time once. [Interval proof](packet_runtime_envelope.rs) · [Generated-coefficient checker](check_packet_runtime_envelope.py) · [Verification receipt](packet_runtime_envelope_evidence.json)

Generate an input with the intended scheduler limits. Fill in each upper cost and any justified lower costs. A zero lower cost works for any nonnegative runtime.

```sh
python3 proof/noise-packets/packet_runtime_envelope.py template --epochs 2 --attempts 3 --commands 7 > /tmp/packet-times.json
python3 proof/noise-packets/packet_runtime_envelope.py evaluate /tmp/packet-times.json
```

If one bound applies uniformly to all primitive operations, pass it as `--operation-upper` when generating the template. The separate `--adversary-upper` sets the total runtime of the driver. Each endpoint is a nonnegative integer or an exact rational string. For a unit-cost arithmetic fixture with two allowed commands, ten epochs, twenty client attempts, an operation upper cost of 1 and adversary upper cost of 20, `time_1` is at most 314 and `time_37` is at most 342 in the chosen units.

The result supplies the runtime coordinates needed when bounding a primitive over the signed query domain. The other arguments in each primitive call, its security bound, the concrete adversary’s resource usage and the correspondence with the measured release still require evidence. A short traffic suffix can use a different resource budget from a complete program that also performs setup. [Resource domain and program limits](query_resources.py)

To replay the evidence, source `scripts/env.sh`, run `python3 proof/noise-packets/check_packet_runtime_envelope.py` and compare its JSON output with the checked-in receipt.
