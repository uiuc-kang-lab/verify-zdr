# Private environments on reached V2 queries

For one fixed host, installation and finite weighted collection of original
bounded trials, a single finite table of private callback answers can
reproduce a deterministic environment on **both** compared runs. On
every positive-weight trial it preserves the original alternate packet
driver's stopped ballot and the installed simulator's actual
`common::session` ballot. Another private environment can use the same
reference proof when its answers agree at the reached queries.
[Substitution and finite representative](substitution.rs)

Each arm records the full private history at an actual consultation.
For the terminal vote the query also includes the saved state and
addressed inbox. Answers include the callback's original trace. A held
turn reuses its selected input, signal and action. Fuel exhaustion
leads straight to terminal scoring, and a problem uses the installed
rejection vote. The source proof follows the original machine command
and receive step, including physical socket returns. The candidate
proof follows the original public move and attempt journal. Checking
agreement on the reference prefix therefore suffices to establish that
the second environment reaches the same next state.

Each arm contributes at most one consultation per unit of original
fuel and one terminal query. `corpus` collects queries from both arms
on every positive-weight occurrence. `record` materializes their
answers, and `replay` uses only that table with a fixed fallback for
absent keys. Repeated queries receive the original answer, including
when they occur on different arms or seeds. All positive-weight
occurrences use the same table. Consequently their original weighted
ballot rates are unchanged when each arm retains its original trial
law and positive denominator. This also applies to different arm
populations by covering the union of their positive supports.

For a partial simulator comparison, `partial_candidate` needs only the
installed driver's reached queries. On a credited positive-weight
occurrence, both environments must give the same callback answers on
those queries under the same original resources and carried seed.
Every other occurrence contributes at most its original weight to
either signed difference between the two stopped vote totals. Dividing
by the complete positive original mass gives the corresponding rate
bound. Reusing a release comparing a deployed real execution also
requires a separate bound for the real arm under the environment change.

The table is a private environment representation for this proof. It
contains information that the public simulator cannot receive. The
size bound counts callback entries. Individual histories and answers
can be large. The deterministic environment must have all the state
needed to answer these queries in its fixed private tape and reached
inputs. Across deployments, transferring a reference certificate
requires the original conditional laws, same host and installation,
shared setup semantics, complete reached inputs and the stated scoring
correspondence. Unseen trials or private answers need their own
coverage. Hardware time and access observations still require their
original execution-law qualification. [Private environment randomness](../padded-v2-private-environment-mixture/README.md)

## Replay

Use the authenticated boundary and roster exports and qualified
toolchain from the common-simulator proof. Set `ZDR_VERUS` and
`ZDR_VERUS_TOOLS` to the selected launcher and tools.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-reached-environment/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker uses one verifier worker. The negative controls change
the rejection ballot condition, omit a reached consultation, and drop
positive-weight occurrences when building the table. [Strict receipt](evidence.json)
