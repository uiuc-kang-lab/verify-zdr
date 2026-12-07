# Distinguishing loss from adaptive attestation issuance

For two finite populations of application setups, the largest possible difference in the probability of any Boolean test of the complete normalized issuer log is the sum of two quantities. One measures which public claim came next, including stopping. The other measures what the issuer returned after a claim was reached. Both are calculated from the two populations' weighted histories. They require no pairing between runs, no shared schedule, and no assumption that the providers agree on every return. [Application theorem](issuer.rs) · [Finite-law proof](law.rs)

## What the observer sees

On the application arm, `observed` calls the original adaptive setup from #351 and returns its ordinary transcript. Its erased proof label expands to exactly the scoped authorization and document activity appended during the call. On the ideal arm, the theorem uses that proof's typed functionality, its initial state, its sequence of public setup prefixes, and its own private commands and coins. Between attempts it advances the *actual* functionality state, including across an attempt that yields no issuance query. Each arm can stop at a different time. The observation starts with the newly generated suffix of issuer activity. If a previously published ledger is also observed, its law must be included separately. [Original issuer refinement](../application-issuance-refinement/README.md)

A reached call contributes a pair consisting of the exact public claim and one of denial, missing document, malformed document, or evidence bytes. An attempt with no query adds no pair. The proof constructs a left inverse of the encoding into #351's visible events. Denial expands to one negative authorization. The three permitted results expand to a positive authorization followed by the corresponding document operation. Differences that exist only in private state or discarded malformed document bytes are outside this particular observer.

## How the accounting works

Give a source population total weight **A** and a simulator population total weight **B**, with arbitrary nonnegative integer weights. At a cell of a public partition, let **s** be its source weight times **B** minus its simulator weight times **A**. The Boolean test maximizing the source-oriented gap accepts precisely the cells with positive **s**. If a partition is refined, the gain is the sum of **|s|** over fine cells where the optimal fine decision changes the old decision. The proof establishes this identity atom by atom and deduplicates repeated rows. It also identifies the final gain with the complement of the existing complete public-overlap certificate. [Measured overlap](../ideal-attestation/header_overlap.md)

At each query depth the calculation uses three partitions.

1. The prefix of already reached claim/return pairs.
2. That prefix and either the next claim or a stop.
3. The prefix through the next normalized return, when there is a query.

The gain from the first partition to the second is charged to scheduling. The gain from the second to the third is charged to feedback. A stopped cell contributes zero to feedback. If both populations determine the next claim or stop by the same deterministic function of the already visible issuer log and depth, the scheduling charge is zero. An adaptive application can use more public information than this issuer log contains. The general theorem keeps the scheduling charge in that case.

Summing to the greatest observed query depth gives exactly the full variation numerator. For positive totals, divide by **A × B**. For zero total on either arm the integer identities still hold and a normalized probability for that arm is undefined. The constructive maximizing observer reads the original visible events, recovers the query/return sequence, and tests its signed mass. This is an information-theoretic observer for the supplied populations. The aggregate gives a bound for every efficient test of the same log as well.

For example, in one regression each arm has two equiprobable two-query runs and identical one-query return marginals. The arms correlate their second returns oppositely with the first. The first return contributes zero. The second return contributes the entire distinguishing probability of one, with zero scheduling charge. Another case has different conditional feedback frequencies but no additional distinguishing power on that branch because the same arm remains heavier on every refined cell. These are finite test distributions. [Regression examples](examples.py)

## Scope and replay

A deployment must supply the joint law of actual reached public attempts and the simulator's lawful initialization, public schedule, private commands and coins. Sampling error and the representativeness of endpoint captures are separate questions. The proof quantifies over arbitrary finite legal source populations and simulator populations with sufficient private inputs. It does not establish that a proposed schedule generator uses only permitted information. Applying the result to a larger observer requires a corresponding law for its additional observations, including packet traffic, private replies, timing or raw device behavior as applicable. No Nitro signing probability or deployment loss has been measured here.

The checker reproduces the prior staged issuer, verifies the complete augmented Verus crate and its dependencies, tests semantic mutations, and enumerates all Boolean observers in the small independent regressions. It accepts the same pinned offline toolchain as #351.

```sh
source scripts/env.sh
python3 -B proof/application-issuance-coupling/check_coupling.py > /tmp/issuance-coupling.json
cmp /tmp/issuance-coupling.json proof/application-issuance-coupling/evidence.json
```
