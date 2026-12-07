# Adaptive observation of attested client request and receipt writes

The reduction covers finitely many adaptively polled client application-write
streams. The observer can interleave lanes, repeat a lane, stop, request zero
bytes, or poll beyond the available data. Each lane denotes a distinct client
attempt's request/receipt stream. An attempt stopped during connection has an
empty application stream. Challenge, offer and handshake traffic remain covered
by their respective packet and transcript results.

## Monitored source and public simulator

The [monitored source](../../tee/boundary/src/receipt_attempts.rs) invokes the
trusted Nitro attestation-and-request driver from the
[attested receipt proof](../attested-receipt/README.md). An established attempt
retains the exact offered evidence accepted under the trust root, matching
challenge and policy approval, and the actual I/O report. A receipt requires
an authenticated response on that approved endpoint with the original ID and
allowed length. The ownership classifier reads this approval, its challenge
and the monitored issuance log. A missing matching issuer, a collision on
encountered binding/deployment inputs, and a reused responder key are distinct
events. Hardware provenance, key custody, root/clock and log completeness still
need independent justification.

At the first poll of a lane, the source fixes the monitored application report.
The public simulator can announce that lane's permitted phase/cut observations
and outgoing ciphertext using the public history at that point. It obtains the
response ciphertext separately, using the history up to the first poll that
reads a receipt digest byte. The source and simulator each run the scheduler
on their own observed history. A hypothetical joint experiment supplies the
two oracles on common finite weighted tapes. This theorem does not construct
that probabilistic coupling from the native application.

The [byte-demand theorem](../../tee/boundary/src/receipt_demand.rs) splits each
poll into its actual request-frame slice, receipt length-header slice, and
half-open digest range. It equates their concatenation to slicing the real
framed byte stream. A poll with cursor `i` and limit `n` intersects the digest
exactly when the receipt has more than four visible bytes, `n > 0`, `i` is
before the end of the receipt and `i+n` passes its four-byte header. To couple
a poll it suffices to match the public phase/cut, the indicated request and
header slices, and the digest offsets. Matching response ciphertexts is needed
by the reduction only when that digest interval is nonempty.

The [simulator](../../tee/boundary/src/receipt_schedule.rs) keeps three caches.
For every finite run from empty caches, each counter has an exact interpretation.

| Operation | Exact number of calls |
| --- | --- |
| Obtain public phase/cut and outgoing ciphertext | Distinct lanes polled |
| Obtain a response ciphertext | Distinct lanes whose digest bytes are read |
| Compute a public receipt digest | Distinct response ciphertexts among those lanes |

The digest cache is shared across attempts. A checked example has two 25-byte
request ciphertexts. The first poll reads the entire first request frame and
all four receipt-header bytes. The next two polls reach the digest on the
second and first lanes, respectively. Although the response oracle can depend
on the preceding observations, both responses in this example are the same.
These three polls trigger two announcements, two response lookups and one
digest computation.

## Weighted reduction and event accounting

Fix a finite sequence of paired tapes with arbitrary nonnegative integer
weights, a finite poll limit and a Boolean test of the adaptive history. Both
the test and scheduler can use the tape's auxiliary public or authorized
inputs. Only source attempts reached by that scheduler must satisfy the
verified report contract.

The [experiment theorem](../../tee/boundary/src/receipt_experiment.rs) bounds
the absolute difference in weighted wins by the weight of tapes where the two
histories differ or a reached receipt lacks a unique key-owning monitored
epoch. This exceptional mass is at most the total tape weight. It is also at
most the sum of the weighted counts of four lane sets on the source path.

1. A reached poll mismatches the required packet slice, response, or phase/cut.
2. A reached receipt attempt's approved claim has no matching issuance.
3. A reached receipt attempt exhibits the specified binding/deployment collision.
4. A reached receipt attempt exhibits responder-key reuse.

A lane contributes at most once to each applicable set, regardless of the
number of polls. Overlap across categories is allowed. A receipt attempted
with no visible payload can count as a monitored scheduling event while using
zero digest queries. The proof also bounds weighted distinct source attempts,
receipt attempts, public announcements, digest queries and polls by the
corresponding reached budgets. For positive total weight, dividing by this
shared weight gives the probability bound. The statement permits zero-weight
tapes and zero polls and uses no independence assumption.

The remaining construction must assign realistic probabilities to these events
and couple the actual interactive packet generation, issuance, entropy,
handler completion, transport leakage and other authorized observations to
the ideal service. The report commitment at first lane poll is a condition
on this model. Proving online generation from a partially executed client or
service, native binary refinement, physical disposal and the complete
application advantage remain separate obligations.

## Real public projection and separately sampled ideal laws

For each monitored source tape, `receipt_public_law::project` defines a real
public oracle. At a lane's first poll it announces the permitted phase/cut and
outgoing ciphertext. When the cached simulator first needs digest bytes it
asks for the response ciphertext. The two lookups can occur at different
points in the adaptive history. The proof shows that both select the same
lane attempt, including when other lanes were polled between them. It
reconstructs the entire source history for the same scheduler and poll budget.
The existing first-event signing classifier consequently assigns zero packet
mass when comparing the source with this particular real public oracle.
Attestation and ownership events are still classified on the source path.
[Projection and first-event proofs](../../tee/boundary/src/receipt_public_law.rs)

The real source samples and ideal public-oracle samples can be separate finite
tables with different sizes, weights and orderings. A sample includes the
auxiliary input shared with its observer and scheduler. Let `L` be the real
table projected to these public inputs, `R` the ideal table, and `W_L, W_R`
their total weights. For any Boolean test of the adaptive application-write
history, its real win count times `W_R` exceeds its ideal win count times
`W_L` by at most

```text
sum over distinct u in L of max(0, L[u] * W_R - R[u] * W_L)
```

Here `L[u]` and `R[u]` each sum every weight on that public input. Swapping
the two tables gives the reverse inequality. Division by `W_L * W_R` for
positive totals gives a statistical-distance bound. It holds for duplicate
atoms, zero-weight entries and observers that stop early. Source validity is
required only on reached attempts of positive-weight rows. There is no need
to provide a joint enumeration or pair a real tape with an ideal tape.

The public input to this statistical bound contains the two response functions
on all histories, including histories the scheduler never reaches. The induced
application test calls only the cached public simulator, with its existing
exact query budgets. To obtain an application advantage from a particular
Noise experiment, one still needs to relate its packet and allowed-leakage
law to these real and ideal public oracles under the applicable computational
model. The theorem does not assign a probability to bad attestation,
hardware, or entropy events. [Packet game](../noise-packets/README.md) ·
[Signing experiment](../online-oracle/README.md)

Replay the strict boundary proof and six semantic controls with
`python3 proof/adaptive-receipt/check_public_law.py`. The checker records the
verified source hashes and individual control results under
`target/receipt-public-law/receipt.json`.

## Replay

Run `python3 proof/adaptive-receipt/check.py` after installing the pinned Verus
toolchain. The checker runs the full boundary crate with `--no-cheating`, then
requires substantive proof failures on nine mutated copies. Its logs and final
source-bound receipt are under `target/adaptive-receipt/`. Set
`ZDR_RECEIPT_PROOF_JOBS=2` to check two independent mutant copies at a time.
