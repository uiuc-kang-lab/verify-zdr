# Indexed terminal coverage of the original weighted packet arms

The existing action-indexed source is queried with the selected outer action
at the exact reached public view. `indexed_cuts::closed` uses the original
`policy_cuts::local_cut` predicate for each permitted action and Stop. A fixed
local action determines its own terminal lookup. The cursor under that action
matches the actual adaptive run up to the first typed append, using
`indexed_terminal::same_first` at each unappended microstep. Following an
append, the proof reads the original policy again at the new journal.
Original optional tickets keep their indices, replies, successors, fuel
debits, and absent ballots.

`host_stop_cut` uses the driver's actual Stop even when the index contains a
receipt for another action at that view. `fresh_silent_cut` covers a qualified
receipt for the exact selected packet action. That callback retires the gate
in one microstep and preserves the reached typed journal and vote. The
original table must contain the exact reached terminal cursor with no reply,
its independent silent license, and the original absent ballot. Observable
or mismatched source reports remain unresolved in the underlying driver.

`indexed_covered_arm::packet_qualified_for_any_policy` derives the existing
`all_policy_application::packet_qualified` predicate with only the terminal
callback specialized on the selected policy and tape. The result uses the
original normalized tables and the positive weighted row law. It separately
requires the row's licensed source, indexed local admissibility and
successor closure, matching original guide and tape, and preservation of
every source-covered row in the arm's claimed mask. Release qualification
still requires giving the actual closures, source qualifications, and
weighted application budgets.

```bash
python -B proof/padded-v2-indexed-packet-qualification/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```
