# Apply the audited exterior reserves to the original V2 bound

The original same-row application accepts a certified reserve vector for
each exterior arm. This article replaces both vectors and checks the
application budget with the new values. The original arms, table laws, root
maps, coverage predicates, graphs, attachment kernels and multiplicities
carry through unchanged.

`available` reads the exact checked graph reserve at each authorized original
root and gives every unauthorized root zero. `rooted_at_limits` qualifies any
supplied vector bounded by that availability on the original positive support.
It needs the checked original graphs and the root-to-tape binding. The old
submitted reserve is absent from those premises. `exact_available_limits`
permits equality with the entire graph reserve.

`measured_on_original_rows` checks that the two new retained masses are the
weighted expectations of the new reserve vectors on their respective
original attached populations. The two uncovered charges still use their
original coverage predicates. `original_trial` rechecks the compact budget
at those masses and uses the exact same-row packet theorem. `across_class`
applies the resulting qualification across lawful policies and original
positive-weight host tapes.

To instantiate the checked limits from a prepared branch, keep the original
complete returned round and its matched successor pair. Aggregate credited
ticket occurrences by that complete round at the original ticket width.
Use their qualified child reserves, omitting timing-blocked rounds and
unlicensed continuation credit. The existing
[checked action entries](../padded-v2-optional-action-minimum/README.md)
require that each resulting claim fit the original overlap and its checked
child reserve. The complete permitted action registry determines the
minimum at each cut. Missing roots and unavailable cuts can contribute zero.
The weighted root values supplied by replay must agree with this construction
or carry their own checked lower-bound relation to it.

Using these values for deployment requires independently qualified original
tables, timing, authorization, packet and uncovered premises, and the new
numeric cap. The theorem checks the formal reserve replacement and
composition. Authentication and interpretation of the release evidence
supply the connection between replayed records and these formal inputs.

Run the one-worker strict replay with the original authenticated exports.
Set `ZDR_VERUS` to the qualified Verus executable or its launcher and
`ZDR_VERUS_TOOLS` to the qualified Verus distribution directory. This replay
uses the Rust 1.100.0 toolchain on Linux AArch64.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3 -B proof/padded-v2-audited-exterior/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```
