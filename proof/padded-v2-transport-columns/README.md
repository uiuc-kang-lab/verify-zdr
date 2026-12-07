# Sparse coupling for the original optional-ticket columns

The inputs are the original weighted ticket occurrences from each arm
and a sequence of sparse arcs. An arc names the two original occurrence
indices and a nonnegative integer mass. Balance is checked separately at
every index, including zero-weight occurrences. Equal ticket values,
repeated arcs, and independently ordered input tables keep their
multiplicities.

`expanded_columns` proves both exact marginal columns of the existing
adaptive law. For every score on either full ticket, summing it over
that original expanded arm gives the same count as projecting the joint
expansion. A ticket contains its original successor and optional reply.
Matching the order of the two input tables is unnecessary.

`original_optional_action` labels both optional columns with the
selected real public action. The sparse retained count equals
`supported::kept` on the expanded joint rows. Only equal present full
replies with supported actual successors at the extended history earn
credit. A missing reply remains absent and keeps its original ballot,
including when both arms are absent.

`adaptive_gap` applies the existing supported-continuation and stopped
laws to the sparse per-action retention certificate. It bounds both
signs of the original independent terminal vote difference for any
lawful adaptive host, using the original common integer ticket
denominator and the product of retained counts. The host receives the
same public projection used by the original policy. Original weighted
arm tables, their common integer refinement, and correspondence of
supported paired states remain deployment inputs.

Run the checker on the pinned Verus toolchain. The strict replay
rejects dropping an exact marginal, crediting an absence, or crediting
an unsupported successor.

```sh
python -B proof/padded-v2-transport-columns/check.py
```
