# All-policy coverage of original terminal packet cuts

`packet_coverage::at_choice` proves that the exact terminal driver at a fixed
state depends on the timed outer policy through its choice at the reached
public history. Replacing that policy with a constant choice preserves the
current command, the response to each machine event, the vote, and terminal
admissibility. The native policy, its private input, the source callbacks, and
the scorer stay fixed. `packet_coverage::stable` requires a local microstep
invariant under each permitted choice, including Stop, and admissibility at
each supporting state. `original_is_terminal_covered` lifts the invariant to
the exact application mask at the original bit, channel row, initial cursor,
and fuel.

`policy_cuts::closed` separately certifies the original optional table at
each supported cut and permitted choice. It requires the original first
append and exact fuel debit, all original ticket indices and successors, and
support at the next model state and extended history. An absent ticket still
requires its source license, actual machine stop at the unchanged journal,
and original absent ballot. Each allowed choice at horizon zero must actually
stop. A forced choice is used only while the current journal remains fixed.
Following an append, the proof reads the adaptive policy at the new journal.

The original pre-pending terminal source is indexed by the gate and the
public history. At a fresh state it provides the same receipt even when the
policy chooses Stop. Stop is always permitted, and that receipt cannot
qualify for Stop. `all_choices_terminal_admissible` proves that all choices
are admissible exactly when the state is non-fresh or the source has no
receipt. The invariant therefore cannot credit a fresh cut with a terminal
receipt across all policies under this source interface.

`policy_cuts::covers_original_row` takes one policy-independent certificate
and any lawful policy. It derives both the original application coverage mask
and the right-table `silent_stop::covered` premise for the same row and
selected native game. A certificate may leave original rows unresolved, with
their original weights still charged by the application.
`covered_arm::packet_qualified_for_any_policy` lifts these row certificates to
the exact arm-level `all_policy_application::packet_qualified` premise. It
preserves both original normalized tables, the positive weighted row law,
its original model/tape and guide, and the requirement that every row named
by the packet source is claimed by the arm.

The closure premises
need evidence about the actual source and the original table for every
supported cut. This article supplies their composition; release evidence must
still establish those premises and the numerical budgets.

```bash
python -B proof/padded-v2-all-policy-packet-coverage/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```
