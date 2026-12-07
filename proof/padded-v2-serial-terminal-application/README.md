# Account for early terminal reads in both serial V2 arms

The same serial game handles pending reads, direct committed returns, and
qualified early terminal receives. A qualified terminal action can retire
the private gate without adding a receive or timing observation. That
stopped trace still needs the arm's certified journal cuts to be covered.
[Early terminal driver](../padded-v2-serial-prepending-terminal/README.md)

The revised coverage predicate starts each original attachment at its
exact orientation-specific hybrid state and follows the original fuel.
It requires both the old coverage claim and admissible terminal status
at every reached prefix of that run. An unresolved early terminal cut
makes the attachment uncovered in that orientation. The existing
application bound charges its original weight and prices the exact
augmented driver in both arms.
[Coverage and bound](terminal_application.rs) ·
[Original-weight accounting](../padded-partial-packet-realization/README.md)

```sh
python3.11 -B proof/padded-v2-serial-terminal-application/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The control permits an unresolved early terminal to satisfy coverage.
[Strict replay receipt](evidence.json)
