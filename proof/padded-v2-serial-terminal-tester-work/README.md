# Scheduler callback budget for the terminal V2 experiment

The theorem instantiates the existing callback meter on
`terminal_application::experiment`. It uses the exact fail-stop driver and
its boundary, direct-return and terminal sources, the same initial enrolled
gate and timed state, and the original policy, test and fuel. A silent
terminal retirement is a reached machine step and its chooser and receive
calls enter the same meter. [Terminal tester theorem](terminal_work.rs) ·
[Terminal application](../padded-v2-serial-terminal-application/terminal_application.rs)

With singleton roster and fuel `F`, operand selection and final replay each
make at most `F` choose calls and at most one receive per choice. Their
combined callback bound is `4F + 1`, including at most one terminal test.
A closed-handshake observer uses at most `2F + 1` calls. Outside channels
come from the original hybrid prefix and empty suffix, giving zero outside
setup work and traffic seals. The bound applies to the original supplied host
and reached decisions. [Callback meter](../padded-v2-serial-direct-tester-work/direct_work.rs) ·
[Singleton roster](../padded-v2-serial-singleton-cost/singleton_cost.rs)

These are modeled external driver callback counts for each tester evaluation.
Full tester pricing requires bounded work inside those callbacks, any
repeated evaluations, primitive challenge operations and actual sampling.
Deployed wall clock and both deployment laws remain separate.

```sh
python3.11 -B proof/padded-v2-serial-terminal-tester-work/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
