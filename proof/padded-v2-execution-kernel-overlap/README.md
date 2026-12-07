# Exact overlap of finite execution kernels

Align the two original integer histograms on the distinct **complete joint
outcomes**, using zero for an absent bin. If their positive totals are
`n` and `m`, the common-width masses are `P_i = m a_i` and `Q_i = n b_i`
on width `D = nm`. The shared mass in bin `i` is
`d_i = min(P_i,Q_i)`. The remaining mass on each side is
`R = D − sum_i d_i`.

For `R > 0`, the checked coupling puts `d_i` on the matching diagonal
and couples the leftover masses by their product divided by `R`. The
proof represents this with integer cells on the refined width `DR`.
When `R = 0`, the width remains `D` and the diagonal supplies the whole
coupling. The original row and column probabilities are exact in both
cases, including zero-weight bins. The residual product contributes only
off the diagonal, because at each bin at least one arm has no leftover.

The attainable mismatch is exactly `R/D`, which is one minus normalized
overlap. In any exact coupling the diagonal mass in a bin cannot exceed
either of its original marginal masses. Summing these ceilings gives the
same lower bound on mismatch at any common integer refinement. The proof
also identifies mismatch with the sum of every off-diagonal cell.

The checker pins the protected kernel audit and its independent finite
tests. Release use requires the authenticated histograms to represent the
complete original conditional laws at the qualified history and action.
The proof supplies no deployment observations.

```bash
python3.11 -B proof/padded-v2-execution-kernel-overlap/check.py
```

[Strict replay receipt](evidence.json)

## From a counter assumption to a worst-case timing bound

Consider a **proposed** release mechanism. For each timed event a trusted
gate samples a fresh uniform integer from 0 through W−1 and adds that many
ticks to its base release time. The simulator samples from this same public
rule. The hidden draw is independent of the paired base times, previous
observations and other side information. The host observes the resulting
release. Include every separately visible deadline, clock, ready signal,
counter reading and private delivery in the application view.

Suppose that, conditional on every still-matched history and every allowed
next action, one can couple the correct two transitions so that, except
with probability q, all of the following hold:

- Both execute the same observable operation, with equal non-timing output.
- Their base times on a common clock differ by at most D ticks. A bound
  in CPU cycles requires a platform-specific conversion that covers wall
  time, scheduling, I/O and timestamp error.
- Agreement on the resulting release time preserves equality of the full
  authorized view and a pair of successor states for which the same
  conditional premises continue to hold. This includes what can be learned
  while the gate is waiting. If an observer sees the base time or jitter
  separately, that observation must itself be coupled.

Given ordered base times with difference d < W, use a uniform draw u for
the earlier release, and (u−d) mod W for the later one. This rotation is a
bijection, so the second draw has exactly its required uniform law. The
release times agree for W−d of the W draws. At d ≥ W charge the whole
step. The [checked lemma](counter_jitter.rs) proves both inverse identities,
the range, and the exact mismatch interval. To replay, source
`scripts/env.sh` and invoke the pinned `$ZDR_VERUS` with
`--edition=2021 --crate-type lib --no-cheating --compile` on that file.

Consequently the step mismatch is at most
`p = q + (1−q) min(1,D/W)`. With initially matched mass at least 1−a
and at most N such events, the full test gap under this **direct real–ideal
coupling** is at most `1 − (1−a)(1−p)^N`. Other steps must preserve the
coupling or have their own loss factors. Conditional per-step bounds give
the product by induction, without assuming independence of the mismatch
events. This reasoning covers adaptive schedules only when the hypotheses
hold uniformly over those schedules. If the coupling is instead from
deployment to model on each arm, apply the product separately on each arm
and add both transfer losses to the model gap.
[Adaptive composition and the two transfer terms](../padded-v2-execution-law-transfer/README.md)

For example, with a = q = 0, D = 1 µs, W = 10,000 one-microsecond ticks,
and N = 100, the timing contribution is at most
`1 − (9999/10000)^100 ≈ 0.009951`. These numbers illustrate a hardware
contract. The eight Qwen trials measured whole-operation latency under one
workload; they establish neither the real–ideal skew assumption nor the
behavior of this proposed gate.

## Buffer the sealed response until a public slot

The selected padded service already allocates a fixed wire buffer. A
candidate release would seal the complete response into trusted memory
and give exclusive ownership of the first response write to an enclave
scheduler. Anchor its slot to a public request-stream milestone available
in both experiments, before secret-dependent work. Starting a fixed delay
when inference finishes preserves its timing variation. Holding the
response in the parent after VSOCK reception also exposes an earlier return.
[Selected service path](../padded-arm64/service.in) ·
[Measured parent observation](../padded-x86-nitro/response-read-pilot/README.md#which-clock-the-parent-can-observe)

The checked model takes the scheduled tick, stop decision and available
transport capacity from a policy on the prior public history. It records
waiting, stop, completion and exact partial-write sizes. If both sealed
responses are ready by the same slot, arbitrary differences in their
ready times produce identical journals for every such adaptive policy and
finite horizon. A host that stops before the slot is included. If one
response is late and capacity is available at the slot, a single probe
can distinguish the two modeled executions. Removing the slot guard
causes verification to fail. [Buffered release theorem](buffered_release.rs)

A deployment must establish that the native scheduler presents this interface.
That includes actual wakeup and first VSOCK visibility, any observable
contention before release, subsequent backpressure and cancellation or EOF.
Ciphertext security, the addressed client's private delivery, receipts,
failures and other visible resource use remain application obligations.
For a timing charge, qualify a bound on the probability of any missed or
observably misexecuted slot on the original coupled paths uniformly over
allowed hosts and environments. On the complementary paths the theorem
supplies timing and size agreement under the modeled transport premises.
A timeout or dummy response also needs explicit application semantics and
a simulator for its delivery; padding alone gives no such correspondence.

### Illustrative 64-byte input contract

Consider one admitted request with at most **64 UTF-8 prompt bytes** before
padding and an output limit of **two tokens**. Assume that for every admitted
prompt of byte length `n`, elapsed guest time from the final request read
through sealed response readiness is at most **1,800 + 5n + 80 milliseconds**.
The fixed cost and per-byte cost must cover parsing, tokenization, inference
and sealing. The remaining 80 ms budgets cumulative pre-readiness delay.
These numbers are illustrative assumptions. The diagnostic campaign did
not establish a worst case for Qwen. A byte cap alone gives no wall-clock
guarantee under arbitrary scheduling.

At 64 bytes the assumed budget is exactly 2,200 ms. The theorem compares the
61,474-byte framed response with an ideal writer that already has its frame
and waits for the same slot. From any shared starting history, for every
adaptive transport policy and every finite horizon, both produce identical
wait, stop, completion and partial-write observations. Consequently any
Boolean test of that journal has **acceptance-probability gap zero** under a
shared distribution of these modeled inputs. At 65 bytes the budget permits
2,205 ms. A host offering one byte of capacity at 2,200 ms can then observe
a wait from the late writer and a write from the ideal one.

The theorem restricts the input domain of the experiment. A deployed claim
would need to bind that restriction to the release, account for observable
rejections if oversized inputs are allowed, justify the readiness envelope,
and connect both actual transports to the shared turns, including wakeup
and first-write visibility. The recorded 384-byte miss is outside this
domain. Ciphertexts, the client's private result and the rest of the V2
experiment retain their separate proof obligations.
[Verus theorem](buffered_release.rs) · [Guest timing campaign](../padded-x86-nitro/slotted-response/diagnostic/README.md)

Replay from the repository root in the pinned proof environment:

```sh
source scripts/env.sh
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --compile \
    -o /tmp/libbuffered_release.rlib proof/padded-v2-execution-kernel-overlap/buffered_release.rs
```

### From bounded input to the full V2 test

For the 64-byte, two-output-token domain, the linear timing budget above
can be replaced by a single readiness condition. Against the always-ready
ideal writer, readiness by the public deadline is necessary and sufficient
for equal modeled journals **for every adaptive transport policy**, given
the same initial history and transport interface. Necessity follows by
taking a single turn with one byte of capacity at the deadline. This
equivalence concerns the selected ideal writer. A simulator with a different
legitimate release schedule would require its own comparison.
[Exact slot criterion](buffered_release.rs)

The full-test composition uses a hybrid execution in which the response writer
is ready immediately and observes the same public slot. For a fixed adversary,
select one efficient ideal simulator before ranging over environments. For
each bounded-input environment and allowed test, two comparisons suffice:

1. Couple the original real execution and the hybrid, preserving each marginal
   with its original weight. Encode the complete stopped V2 test view,
   including the environment tape or state used by the test, all timestamps,
   ciphertexts, prior and later events, their ordering, and all addressed
   private deliveries. Split out the modeled response journal reversibly.
   Charge a pair's entire weight unless the views match directly or its
   remaining fields match and the on-time theorem certifies the response
   journal. Direct matching accommodates an identical early stop. Let
   **δ** be an upper bound on charged weight divided by total weight.
2. Bound the hybrid–ideal gap for the same full test by **ε**, using the
   simulator's permitted inputs and the prescribed resource budget. This
   comparison retains the application and cryptographic obligations, including
   genuine client results. It must hold for the same simulator across all
   admitted environments.

The checked conclusion is **Adv ≤ min(1, δ + ε)**. The proof sums pointwise
over the paired executions and then applies the second comparison. It needs
no independence between misses, stops, transport effects and private results.
The implementation uses finite integer weights and a shared positive
denominator. Rational probabilities can be put over that denominator.
Exact real–hybrid matching is a sufficient, potentially conservative
certificate; computational indistinguishability enters through ε.
[Full-test composition](bounded_application.rs)

These comparisons are deployment obligations. The Verus result quantifies
over supplied tables and tests. Instantiation requires faithful original
laws and the complete V2 view, including execution effects outside the
writer. A one-byte prompt illustrates the gap: two abstract implementations
can have identical public write journals while only one delivers the
specified private result. A test of that delivery then has advantage one.
The existing checked [private-delivery example](../padded-v2-terminal-view-bound/fixture.rs)
exhibits this distinction. The 64-byte restriction supplies no numeric
upper bound on either comparison by itself.

Replay the composition and the timing theorem together in the pinned
proof environment:

```sh
source scripts/env.sh
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --compile \
    -o /tmp/libbounded_application.rlib proof/padded-v2-execution-kernel-overlap/bounded_application.rs
```

### Relaxed conditions on the bounded domain

For each actual adaptive policy and finite stopping horizon, the writer can
miss the 2.2-second slot and still have **zero response-journal gap**. Inspect
the always-ready ideal writer's turns until it stops. The two modeled journals
differ **if and only if** the ideal writer records a positive write at a tick
strictly before the real response is ready. Before the first such turn, both
journals agree, so the host sees the same history and selects the same turn.
At that turn the ideal journal records a write and the real journal records
a wait. Subsequent adaptive actions cannot erase the differing prefix.
This is the condition now used by the full-test composition. It admits
stops, exhausted horizons, and zero-capacity turns throughout a missed slot.
For example, readiness at 2.4 s is harmless on a path whose first write
opportunity is at 2.5 s. A policy offering capacity at 2.2 s can expose
the same miss. A bound claimed across hosts must cover both policies.
[Exact exposure theorem](buffered_release.rs) · [Composition](bounded_application.rs)

For a **direct statistical bound on the full V2 view**, the existing finite
stopped-view theorem also permits dispensing with the intermediate writer,
deadline, shared schedule and row pairing altogether. For fixed original real
and ideal laws, write P(v) and Q(v) for the probabilities of the same complete
observable view v. The exact maximum gap over all Boolean tests is
**1 − Σᵥ min(P(v), Q(v))**. A certified lower bound c on that sum already
gives advantage at most 1 − c, leaving all unqualified probability in the
bound. This comparison allows unrelated internal executions and different
timing distributions; it only credits overlapping probability on identical
complete observations. An illustrative c of 0.9 would give 0.1. No such
value is established by the bounded-input campaign.
[Exact finite-view theorem and partial counts](../padded-v2-terminal-view-distance/README.md)

This exactness is for unrestricted tests on finite views. Computational V2
can also use a reduction for its budget-limited tests when statistical
overlap is small. Either route requires the genuine bounded-domain experiment
laws, the full authorized view (including stopped prefixes and private
deliveries), and a single admissible efficient simulator per adversary across
the allowed environments. When the host or environment can select a prompt,
the claim must hold for those choices; a favorite-input average cannot
replace the quantified experiment.

### A positive overlap in a conditional one-request model

A simulator can guess the private prompt without being told its length. For
canonical UTF-8 let A(0)=1 and A(n)=0 for n<0. Partitioning by the first
Unicode scalar gives A(n)=128A(n−1)+1920A(n−2)+61440A(n−3)+1048576A(n−4)
for n>0. Let N be the sum of A(0) through A(64). It lies strictly
between 2^459 and 2^460. The simulator draws one uniform 1,024-bit word,
takes its residue modulo N, then unpacks that rank into a prompt. If
2^1024 = kN + r, the first r ranks have k+1 preimages and every other rank
has k. The worst-case hit probability is therefore exactly **k / 2^1024**,
approximately **6.444944393 × 10^−139**. This is 1.91874464 times the
earlier 460-bit floor. The fixed draw keeps the work bounded: one
remainder calculation and at most 64 scalar decisions, without retries.
The executable calculation tests the residue boundaries and compares short
strings against an independent UTF-8 decoder. [Count and sampler](prompt_guess.py)

Among single guesses made without input information this is optimal for a
1,024-bit uniform draw: some prompt receives at most floor(2^1024/N) words.
Even with arbitrary randomness, some prompt has probability at most 1/N
because the N probabilities sum to one. The achieved fraction of that upper
limit is 1 − r/2^1024, greater than 1 − 2^−564. This upper limit concerns
exact prompt guessing; different prompts may still yield matching views.

For one request, draw the word independently after input selection and
before the first guess-dependent observation. Only the guessed prompt
passes to the continuation. Use one lawful, resource-bounded simulator
across environments. Assume a coupling with the genuine experiment
marginals in which, conditional on a correct guess, the complete stopped
views match with probability at least q for every selected input and
allowed host and environment. This includes the pre-input history,
transport, protected state, addressed private result and stops. Paths
stopping before input selection need the same agreement credit or separate
accounting. The simulator does not need to learn whether its guess was
correct.

Multiplying the conditional agreement probability by the worst-case hit
probability and averaging over original weights proves **c ≥ q × k / 2^1024**.
This counts only matches on correct guesses. For exact replay on a hit,
q=1 gives the numerical floor above. The measured deployment has no
established positive uniform q. A substantially better conditional bound
could credit full-view matches on incorrect guesses, for example via a
proved partition into fewer observable behaviors with lawful representative
continuations. The current measurements do not establish such a partition.

### Crediting observations without guessing a prompt

Choose a projection X of the full authorized view and let Y retain everything
needed to reconstruct that view given X. For a fixed environment let P and Q
be the original real and ideal laws. For each x with positive mass in both
arms let s(x) be the overlap of the conditional laws of Y given X=x. Then

    full overlap ≥ Σ_x min(P(X=x), Q(X=x)) × s(x).

This follows by applying min(ab, cd) ≥ min(a,c) min(b,d) in every complete
view bin. The checked integer theorem uses common denominators separately
for the projected masses and the conditional masses, and sums over disjoint
bins. Bins absent in either arm contribute zero. Certified lower bounds
can replace either factor. This admits different internal prompts and
schedules producing the same view. It requires neither independence of X
and Y nor a positive conditional bound in every bin. For a deployment
guarantee the resulting sum must be lower bounded uniformly for the allowed
environments and hosts using the same admissible simulator per adversary.
[Checked arithmetic](conditional_overlap.rs)

The eight held-out public hello launches give a scale comparison. For the
frozen smoothed simulator, the minimum empirical overlap over any **single
fixed deadline bit together with the ordered body-read sizes** is
584095/1048576 (55.70%). Revealing exact header delay in nanoseconds
alongside the same sizes reduces the overlap to 5/16777216 (0.0000298%).
The empirical real law places mass on eight measured times, whereas the
simulator spreads its time mass over millions of ticks. Neither number
estimates the worst-case complete-view overlap of deployed V2. Projecting
a view can only increase its overlap. A coarse overlap alone therefore gives
no positive lower bound for the complete view. In particular, treating the
remaining conditional overlap as one would credit unobserved agreement.
[Prospective design](../padded-x86-nitro/response-read-pilot/heldout-plan.md) ·
[Exact finite comparison](../padded-x86-nitro/response-read-pilot/heldout-evidence.json)

### Optimized result for the 64-byte domain

The client reads the input bytes through EOF, validates UTF-8, and encodes
the text bytes directly with the fixed token count. The input check yields
no smaller alphabet or vocabulary for this calculation.
[Input path](../../tee/nitro/src/bin/client.rs) ·
[Request encoder](../../tee/nitro/src/protocol.rs)

The 1,024-bit draw improves the earlier 524-bit floor by a relative
8.88 × 10^−21. Its relative shortfall from the exact-guess supremum 1/N
is only 5.35 × 10^−172. Since N is odd and greater than one, it cannot divide
a power of two. Exactly uniform guessing requires a different randomness
interface or allowing an unbounded worst-case number of fair-bit draws.
The rounded coefficient for the strict finite-draw model is therefore
**6.444944393326449 × 10^−139**. This is a conditional contribution to c
multiplied by the on-hit agreement floor q.

For the complete deployed view the certified floor is **0**. The
[sharpness witness](conditional_overlap.rs) gives the mathematical reason:
fix one prompt, and let the projected observations coincide with probability
one. For any rational a/u between zero and one, put mass a/u on a common
complete view and the remaining mass in disjoint complete-view bins. The
original marginal totals are preserved and the overlap is exactly a/u.
Setting a=0 shows why even perfect projected agreement cannot force any
positive full-view credit without information about the remaining fields.
This is a witness about the available inference, not an estimate of the
real Qwen overlap.
