# Construct a coupling of the original conditional reply tables

At a fixed history and action, give each arm its original ordered
occurrences and nonnegative integer weights. Each occurrence carries its
complete optional reply and its own successor. The candidate support
lists triples of a present complete reply, a left successor and a right
successor that may continue together after that reply.

The constructor normalizes each arm to the least common multiple of its
total weights. It sends as much integer weight as possible between
eligible pairs. Occurrences with identical complete replies and successors
share a search vertex because they have exactly the same eligible partners.
The solver expands each positive class match by consuming the original
occurrences in order and checks the per-index marginals. A residual path
can reverse an earlier match when that
allows another occurrence to continue. It completes both marginals with
the remaining occurrences, including absences. It stores only positive
pairs and their multiplicities. A weight of a trillion costs the same
number of pair entries as a unit weight on the same single pair.
[Pairing and certificate checker](pairing.py)

The certificate contains the two occurrence indices and weight for each
pair, the common width, the retained weight and a cut on the two index
sets. Every eligible pair from the selected left set ends in the selected
right set. Any eligible flow therefore uses at most the supply outside
the left set plus the demand inside the right set. When the listed
coupling retains exactly that amount and reproduces both individual
occurrence marginals, it attains the maximum at the stated refinement.
This proves the reported optimum independently of the search that found
it. Duplicate original occurrences keep separate indices. Zero-weight
occurrences receive no mass. [Cut proof](transport.rs) ·
[Connection to original optional ticket columns](../padded-v2-transport-columns/README.md)

## Prepare a release action

Run the following command on the protected evidence host before committing
the branch, qualification and review digests.

```sh
python3 -B proof/padded-v2-transport-cut/build_action.py request.json
```

The request supplies the existing compact `branch`, its `node_index`, the
original `action` digest, an `eligible_children` array of child node indices,
the Boolean `optional_ticket`, and `public_replies`. Use the original public
reply projection for a projected branch, and JSON null otherwise. The branch
supplies the original left and right tables and the enrolled ticket width.
The width must be a positive multiple of the least common width. The list
of eligible children identifies the continuations for which credit is being
prepared. Provide the independently qualified successors and timing
conditions when using them for a release.

The result includes `action_table` in the normal compact branch format,
the coupling certificate, the supported ticket count at the branch width,
and the input digest. The preparer checks original reply, child depth,
successor states, full history and public projection. For optional-ticket
release pricing it enforces the existing unique-successor-per-reply rule.
It uses the ordinary release action checker to replay the result with unit
child reserves, measuring supported ticket *count* at this one cut.
[Branch action preparer](build_action.py) · [Release action replay](../padded-v2-serial-release-bound/branch_audit.py)

Insert `action_table` into the branch before the usual qualification and
signing. The original release entry point recomputes timing exclusions,
child reserves, allowed-action coverage and the checked branch reserve.
If child reserves differ, maximizing the number of supported tickets
need not maximize the final weighted continuation reserve for a general
successor relation. On the narrower optional-ticket path, each eligible
complete reply has one successor per arm, so its independent marginal
minimum can be weighted by its actual child reserve.
[Optional whole-branch preparation](../padded-v2-reply-reserves/README.md)

An existing
commitment to a particular joint law also requires that exact law or a
newly qualified comparison. The output is for protected review.
[Signed release replay](../padded-v2-serial-release-bound/README.md)

The exhaustive tests compare against every integral coupling for 1,024
small table and support combinations, and include an augmenting-path
case, unequal arm totals, stopped outcomes and large weights.
[Tests](test_pairing.py) · [Strict proof receipt](evidence.json)
