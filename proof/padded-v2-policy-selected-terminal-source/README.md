# Policy-selected terminal source

An action-indexed protected source takes the serial gate, the complete
authorized public view, and the exact concrete outer action. The adapter
specializes it to the existing terminal source for one fixed policy and host
tape. `lookup_at_choice` checks that it selects the entry for the action
chosen from that public view. Explicit Stop skips the lookup and yields no
terminal receipt. The fixed tape identifies the host's actual choice in
the comparison. An implementation can index the source when that action
is issued on the enrolled boundary. The tape and the table of possible
receipts stay outside the public observation.

- `same_plan` preserves the original plan when the specialized answer agrees
  with the independently supplied original source at the inspected fresh cut.
  `same_driver` and `same_experiment` give extensional equality when that
  agreement holds at every fresh state in their domain. Enrollment, journal,
  tape, test, roster and fuel carry through the existing experiment.
- `host_stop` certifies admissible Stop with no remaining machine command.
  `silent_matching_cut` uses the original terminal qualification for the
  selected Packet and reuses the checked Local retirement. With positive
  fuel, it commits the exact terminal result, leaves the entire timed and
  raw state and scored journal intact, and preserves the reached vote.
- `unresolved_if_unqualified` preserves the unresolved disposition when the
  selected entry carries an observable failure or fails the original
  qualification, including a receipt for a different action.

The protected action table and its correspondence to actual native receipts
remain source premises. If an existing action-blind source supplies a receipt
on Stop, it fails the agreement premise for that specialization. Each tape
and policy in a mixture needs its own qualified native correspondence.
The [fixed-source all-policy article](../padded-v2-all-policy-packet-coverage/README.md)
continues to apply to its original experiment.

Run the replay with the authenticated boundary and roster exports and the
configured Verus toolchain.

```bash
python3 -B proof/padded-v2-policy-selected-terminal-source/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The strict replay compiles the authenticated predecessor graph and the adapter
with one Verus worker. Its controls reject reusing a receipt on Stop and
dropping source agreement. [Replay receipt](evidence.json)
