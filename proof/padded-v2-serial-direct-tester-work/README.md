# Scheduler callback budget for the direct-return V2 tester

The proof uses the exact driver, original fuel, full timed test, address and
epoch of the weighted direct-return application. It derives the outside
channels from the original singleton hybrid. Their setup requires zero
work in every existing setup category. The selection and observer scans
execute zero outside traffic seals, including in the closed-handshake case.
[Direct tester theorem](direct_work.rs) · [Original roster](../padded-v2-serial-singleton-cost/singleton_cost.rs)

The reached chooser counts include intercepted commands, denied operations,
Local steps, and a reached stop decision. Each scan step calls the receiver
once. Delivering an intercepted challenge reply charges its receive against
the earlier intercepted choice. The operand selection and final replay
each use at most `F` choose calls and at most one receive per choice.
Selection makes no test call. Final replay makes at most one. This gives
a combined bound of `4F + 1` scheduler callbacks. A closed-handshake
observer takes one scan and uses at most `2F + 1` callbacks. These counts
allow any host and environment accepted by the original driver.
[Callback definitions and bound](direct_work.rs) · [Original two-send tester](../padded-interleaved-roster/tester.rs)

These modeled counts cover one selection and final replay evaluation.
Complete tester pricing also needs the costs inside each driver callback,
including its full-view policy and source authority work, plus any repeated
evaluations, challenge operations and sampling. The result is a callback budget rather than a
deployed wall-clock bound. The runtime must still substantiate the singleton
roster and both conditional laws.

```sh
python3.11 -B proof/padded-v2-serial-direct-tester-work/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
