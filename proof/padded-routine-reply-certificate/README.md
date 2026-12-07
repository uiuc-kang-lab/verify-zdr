# Shared transport witnesses for routine V2 replies

At a reached action, keep the original two weighted transition tables. Each
entry retains that arm's actual successor and complete reply. A plan supplies
an index into each table for every ticket. The routine portion also supplies
one common transport witness per ticket. The exceptional portion supplies
the remaining pairs of indexes. Both index columns must be permutations of
their original ticket positions. This preserves duplicate rows with their
original multiplicity and keeps every exceptional row in the denominator.
The checked projection proves equality of each column's sums for every test
of its complete transition value. [Indexed projection](routine.rs)

A routine ticket credits one agreeing return when its two public replies
refine the same transport witness, its actual environment deliveries agree,
and its actual successor pair is supported at the extended history. The
certificate reuses the common public reply computation. Each arm still has
to establish correspondence to that reply. Timing brackets remain separate
evidence. If a returned clock value belongs to the public reply, the
certificate requires equality of the actual value before crediting that row.
A pending observation is a complete reply when the interface reports it.
[Routine agreement](routine.rs) · [Complete reply type](../padded-common-host-envelope/envelope.rs)

Concatenating the routine and exceptional portions supplies the existing
policy-uniform envelope directly. The routine count is a sufficient lower
bound on retained mass. The assembled system keeps each original transition
table, the set of allowed actions, and the support relation. The plans live
in the proof coupling and introduce no runtime input to the host or simulator.
The example pairs two equal pending observations with distinct successors and
retains a third exceptional pair with differing returned bytes. Deployment
still needs evidence for the actual tables and the covered routine tickets.
[Conditional envelope](../padded-supported-reply-envelope/README.md) · [Packet-fee composition](../padded-host-envelope-composition/README.md)

Replay with the pinned Verus environment.

```sh
python3.11 -B proof/padded-routine-reply-certificate/check.py
```

[Checker](check.py) · [Verification receipt](evidence.json)
