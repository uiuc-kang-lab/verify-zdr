# Native cutoff mass on the original packet occurrence law

The article uses the ordered original roster and the ordered conditional
atom list for each roster row. Each occurrence has a row index, atom index,
certificate identity and weight equal to the product of the two original
weights. Repeated rows, repeated atoms and zero weights retain their
positions. If every positive roster row has the original conditional
copy mass `c`, the full denominator is `c` times the original roster
mass.

The mass partitions into absent certificates, typed-only certificates
and certificates independently replayed for the exact original cut.
An identity set records which replay obligations have passed. Grouping
by identity adds the weights of all its occurrences. Repeated evidence
can share verification work, and the arithmetic still accounts for
each occurrence.

With integer precision `d > 0`, the true local cut cost is bounded by
the weighted replay caps plus `d` times the absent and typed-only
mass. The full normalization is `d` times the attached denominator.
Positive native occurrences require a matching native cut and a valid
local cap. Residual occurrences are charged the full unit bound.
This result concerns local cut cost.

For a single addressed cut event, the necessary interval for its
probability is the native matching mass divided by the attached
denominator up to that same ratio with the entire unknown residual
added to its numerator. The proof assumes that each native occurrence
carries the correct label for that event. An event with no replayed
labels starts at zero. Each signed asserted distribution must still
satisfy the joint constraints of its own original law.

`mix_tape_rates` averages bounds over the original host tape weights
using each tape's own attached denominator. Each positive tape supplies
an exact integer rescaling to a positive common denominator. The
mixture denominator is that common denominator times original host
tape mass. Apply the result independently to each arm.

Run with the pinned Verus toolchain. The default uses
`--no-cheating --compile` and one verifier thread. The negative control
rejects treating unverified typed evidence as a known native event.

```sh
python proof/padded-v2-native-cut-weight/check.py
```
