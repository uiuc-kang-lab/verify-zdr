# Adaptive deployment-to-model execution-law transfer

For each original host tape, qualify two couplings independently. The first
pairs the deployed real execution with the reviewed real model. The second
pairs the deployed ideal execution with the reviewed ideal model. Each
coupling has a finite weighted initial distribution and a finite weighted
conditional successor law at every supported paired history. The local
records carry the complete path information needed by the original law
and terminal test. Initial and conditional projected laws agree with the
original local distributions for every probe, including when occurrences
are repeated or ordered differently. `path_marginals` derives equality
of these projected laws through every prefix of the fixed horizon.

Both executions apply the same host policy to the same host random tape
and their own complete authorized views. A matched pair has equal views and
stop status, so the two choices at that cut coincide. After a discrepancy,
each side continues from its own authorized view with the same original
policy and host tape. A policy stop preserves the local record and view and
latches the stopped state, which is absorbing. Remaining horizon levels
can carry this state without adding observations. The private support
certificate governs which histories are covered and contains every
positive successor of every supported cut.

The coupling tracks whether the complete prefix is still matched. A child
can retain this mark only if its parent was matched and the child's views
and stop status agree. At initialization the matched mass is at least
`1 − e_initial`. At every reached marked prefix before round `i`, the
conditional mass of marked successors is at least `1 − e[i]`.
`matched_mass_step` averages this local inequality on a current
distribution. The horizon induction explicitly gives zero final
matched mass from an unmarked prefix. Starting from the initial law it
gives final matched mass at least

```text
retained = (1 − e_initial) × product_i (1 − e[i]).
```

On matched terminal paths the original tests agree. The coupling therefore
bounds the absolute deployed-to-modeled test gap by `1 − retained` in
each arm. `deployment_gap` uses both arm bounds and the separately reviewed
model gap `b`, giving

```text
min(1, b + (1 − retained_real) + (1 − retained_ideal)).
```

`common_tape_average` lifts these signed pointwise bounds to the original
common weighted tape law. The arithmetic is over mathematical reals and
applies to the exact rational numbers evaluated by the release checker.
The argument uses a conditional bound at each covered prefix, including
absences or stops when they are observable. It makes no independence
assumption about the events and assigns no probability to adaptive host
choices. A bound for an entire policy class requires the stated premises
for each lawful policy and original tape in scope.

Qualification must establish that the initial and conditional source laws
describe the actual deployment and the exact reviewed model, including
their full permitted observations, stopping, and terminal tests. Signed
numbers or a trace of selected executions alone do not establish those
premises. The receipt pins the release arithmetic and its tests for source
identity alongside the standalone checked theorem.

The [strict replay receipt](evidence.json) records the proof inputs and
negative controls. Set `ZDR_VERUS` to the qualified executable or launcher
and `ZDR_VERUS_TOOLS` to the qualified distribution directory.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3 -B proof/padded-v2-execution-law-transfer/check.py
```
