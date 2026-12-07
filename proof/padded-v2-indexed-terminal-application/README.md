# Application bound for one action-indexed terminal source

The theorem `across_lawful_policies` fixes a single terminal receipt function of
the addressed gate, public host view and selected action. It uses that same
function for every host policy lawful on the original positive tape support.
Explicit host Stop yields no receipt in the policy specialization.

For each positive original tape and lawful policy, the original terminal
callback must agree with the specialization wherever the driver can query it.
The existing paired ballot, terminal coverage, optional-ticket attachment,
exterior, count and cutoff qualifications apply to the **original** experiment.
The proof transports both arms' qualifications using equality of the complete
experiment and of the terminal coverage predicates. It then invokes the
original same-row theorem on the specialized enrollment. The roster, arms and
classification remain fixed by tape. The policy substitution preserves the
tester; specialization of enrollment changes only the terminal callback.

The mixture keeps every original tape occurrence and weight, including
duplicate and zero-weight entries. If `a` and `b` are the common conditional
denominators, `d` is precision, and `mass` is original tape mass, the two
mixture rates use denominators `a * mass` and `b * mass`. Their absolute
difference is at most the original weighted mean of
`min(tape_allowance, d) / d`. No schedule frequencies or additional public
observations enter the rate. The stated source correspondence and original
trial qualifications require deployment evidence.

For the specialized source, the packet qualification in each arm follows
from local checks on every claimed positive-weight row. At a covered
state, the checks can admit both a host Stop and a packet receipt with
no reply. Applying that result to the original experiment still requires
the source correspondence above and the original ballot and exterior
budgets. [Original weighted packet arms](../padded-v2-indexed-packet-qualification/README.md)

Run the checker with the already-qualified confined boundary and roster
exports on the pinned Verus toolchain. Its default verifies the complete
joined graph with `--no-cheating --compile` and uses one verifier thread.

```sh
python proof/padded-v2-indexed-terminal-application/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```
