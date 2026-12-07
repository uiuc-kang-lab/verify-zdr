# Full application proof: status and completion criteria

## Status of the padded x86-64 V2 claim

For the [rebuilt x86 enclave](../proof/padded-x86-nitro/rebuild-2026-12-03/README.md)
with the [pinned Qwen model](../proof/padded-x86-nitro/rebuild-2026-12-03/session/policy.json),
the current deployment-wide upper bound on the absolute real–ideal acceptance
probability difference is **1 (100 percentage points)**. For every host tape
lacking qualified original-arm evidence, the release calculator assigns a
ceiling of one. Averaging that constant over any original tape law gives one.
This is a worst-case ceiling. The observed advantage remains unknown.
The four deliberately stopped or failed development launches establish individual
observations. Their counts have no original probability weights.
[Release calculation](../proof/padded-v2-serial-release-bound/check.py) ·
[Hardware evidence](../proof/padded-native-v2-hardware-stops/README.md)

A separate instrumented Qwen image measured when the sealed response was ready
inside the guest. A 384-byte prompt took 9.497 seconds with a two-token budget
and the parent saw the first response at 9.497 seconds. The public 2.2-second
release slot therefore misses even on a successfully completed request. This
identifies a concrete obligation for timing simulation under the original
execution laws. [Four-launch diagnostic, replay and next proof obligation](../proof/padded-x86-nitro/slotted-response/diagnostic/README.md)

An illustrative bounded-input theorem gives **zero distinguishing advantage
for the modeled response timing and partial-write journal**. It assumes
at most 64 prompt bytes, two output tokens, a worst-case readiness envelope
of 1,880 ms plus 5 ms per byte, and shared public transport turns. Applying
it to the release requires evidence for those premises.
[Bounded-input theorem and scope](../proof/padded-v2-execution-kernel-overlap/README.md#illustrative-64-byte-input-contract)

For this bounded domain the full-test composition gives
**Adv ≤ min(1, δ + ε)**. Here δ bounds the original real–hybrid weight
of unmatched complete views, and ε is the hybrid–ideal gap for a single
admissible simulator per adversary. The timing theorem discharges the
response-journal component on covered paths. Neither comparison has a
qualified nontrivial deployment value for this domain.
[Full-test theorem, minimal readiness condition and instantiation requirements](../proof/padded-v2-execution-kernel-overlap/README.md#from-bounded-input-to-the-full-v2-test)

The timing comparison can also credit late responses on paths where the ideal
writer has no positive write before real readiness. For a direct statistical
bound, certified overlap of the original complete stopped views suffices,
without a common transport schedule or universal readiness deadline.
[Relaxed assumptions and their scope](../proof/padded-v2-execution-kernel-overlap/README.md#relaxed-conditions-on-the-bounded-domain)

A prospective four-launch pilot tested the first response body read on the
same Qwen workload. One read returned 57,344 bytes and required a second
read for the remaining 4,126. The other three returned all 61,470 bytes in one
call. This rules out an always-complete read as an exact model of the measured
transport. The pilot supplies real-arm evidence for checking a simulator's
partial reads. None of the seven release-wide loss ceilings follows from these
four observations. [Trial data, replay and term-by-term assessment](../proof/padded-x86-nitro/response-read-pilot/README.md)

A separate prospective test on eight fresh Qwen launches accepted a failure,
a header later than 2.2 seconds, or a split body read. It accepted one real
launch and neither outcome of the two-delay simulator, giving an observed
gap of **1/8**. The one-sided 95% upper confidence bound for this test's mean
conditional gap over the campaign is **0.558**. [Plan, observations and statistical scope](../proof/padded-x86-nitro/response-read-pilot/README.md#prospective-comparison-with-the-two-delay-simulator)

The untrusted parent relay can timestamp a successful VSOCK response read
before its TCP send. A fresh traced launch witnessed that ordering. On the
eight earlier header measurements, the best possible zero-exception
coupling to the two-delay simulator requires 717,926,547 ns of skew.
The proposed 1 µs timing assumption fails on those finite laws.
[Parent observation and skew calculation](../proof/padded-x86-nitro/response-read-pilot/README.md#which-clock-the-parent-can-observe)

A replacement simulator calibrated on the prior eight rows was frozen before
eight further Nitro launches. On those held-out rows its largest gap over
one passive deadline and the complete body-read pattern was **44.30%**,
compared with **50%** for the two-delay simulator. Exact timestamp tests
could still distinguish the smoothed law from the finite validation law
with gap greater than 99.99%. [Held-out design, witnesses and scope](../proof/padded-x86-nitro/response-read-pilot/README.md#held-out-test-of-a-smoothed-timing-simulator)

A separate x86 candidate now gates its first response write **inside the
enclave**, 2.2 seconds after the complete fixed-width guest request read.
Two attested Qwen launches produced the genuine result. Their traced parent
VSOCK intervals were 2.201157 s and 2.200675 s. The candidate requires its
own release approval and bounds on missed slots, wakeup, fragmentation and
other observable differences. [Implementation, measurements and remaining premises](../proof/padded-x86-nitro/slotted-response/README.md)

| Remaining obligation | Evidence needed to close it |
| --- | --- |
| Identify the release and trust assumptions | Operator approval of the exact client, verifier, model, enclave, simulator, policy and enrolled platform identity. Bind the attestation, native code, cryptographic and lifecycle premises used for these artifacts. |
| Qualify both original execution laws | Independent evidence for the real and comparison arms under the claimed host and environment choices. Preserve original weights, failed enrollments, partial operations, deadlines, public observations and addressed private deliveries. Charge unresolved mass. |
| Establish the simulator guarantee | Fix one efficient simulator per adversary and justify its authorized inputs, routing, costs and stopped observations across every admitted environment and terminal test. Bound response prediction errors and the continuation from each reached decision. |
| Derive the release bound | Compose the packet, deployment and simulator comparison terms on those same laws. Replay the signed selection against an independently reviewed advantage threshold. |

[Application target](security-experiment-v2.md#application-target-and-deployment-obligations) ·
[Signed release replay](../proof/padded-v2-serial-release-bound/README.md)

### What would lower the full bound

For the all-policy reference calculation, let `w` be an original host tape's
normalized probability, `c = 1 − packet_upper` its qualified packet credit,
and `L` the sum of the two exterior losses and two uncovered charges on that
tape. The calculator clips each tape separately, then averages. Its exact
reference ceiling is therefore **1 − Σ w × max(0, c − L)**. To get below
one, at least one tape of positive original probability must have strictly
more packet credit than its losses. To meet a given target, the weighted sum
must reach at least one minus the target. Transferring the reference result
to the deployed laws and the installed simulator requires their additional
qualified comparisons. [Release arithmetic](../proof/padded-v2-serial-release-bound/check.py)

An audit of the two protected Qwen header packages verified all 17 and 23
digest-named files respectively. They contain the signed real-arm route,
typed receive, public and complete replies for that receive, clock and
unsigned timing draft. Neither package contains an original population with
weights or an ideal-arm terminal journal. The receipt's complete reply ends
at this receive; a terminal test can also see subsequent deliveries and stops.
Even two populations with identical observed header distributions can have
disjoint terminal journals if a later observable differs on every run.
The existing evidence therefore gives zero certified credit toward the
weighted sum above. The true overlap is unknown.
[First package](../proof/padded-native-v2-header-return/timing.json) ·
[Custody-backed package](../proof/padded-native-v2-header-return/custody-timing.json)

### Obtaining the release inputs

1. The release owner starts with the [rebuilt x86 artifact identities and hardware replay](../proof/padded-x86-nitro/rebuild-2026-12-03/README.md). Confirm the selected verifier digest, which changed on rebuild, and the exact simulator, policy and platform. The operator supplies the approved build receipt, signed policy and trusted public-key fingerprint through the release channel. For each enrolled launch, prepare and sign the installation payload before capture. [Release gate](../tee/RELEASE.md) · [Installation and capture commands](../proof/padded-native-v2-serial-qualification/README.md)
2. The security reviewer chooses the maximum acceptable absolute difference between real and ideal acceptance probabilities, records it as the exact rational manifest field `target`, and binds it to the claimed scope. The installed simulator's response cutoff is a separate parameter. For a sampling claim, record the permitted false-approval risk and sampling plan before drawing. [Manifest fields and campaign replay](../proof/padded-v2-serial-release-bound/README.md)
3. The experiment owner specifies both arms' original setup, workload, host randomness, schedule, environment and stopping rule. For a finite experiment with known weights, enumerate or derive the weights and record stopped views on both arms. For empirical evidence, draw from a justified sampling law and keep failures, partial I/O, deadlines, private deliveries and unresolved trials. A hardware run supplies real-arm observations. The ideal arm requires a corresponding execution or derivation from its model under the selected inputs. The implemented residual sampling campaign covers its defined finite packet population. Extending a bound across environments requires a proof that the same simulator covers them. [Original-arm review](../proof/padded-v2-serial-release-bound/README.md#signed-release-review) · [Residual sampling procedure](../proof/padded-v2-serial-release-bound/README.md#post-plan-campaign-replay)
4. The independent observer verifies the enrolled capture. For a nominated response receive, obtain the model's expected frame independently and compare it to the protected captured frame. Run `qualify.py prepare`, sign the resulting bytes, then run `qualify.py verify`. The release reviewer binds the arm-law evidence and target to the manifest and supplies its digest through the trusted review channel. Replay the signed manifest with the protected evidence directory and, for the installed simulator comparison, its signed response attachment. [Observer procedure](../proof/padded-native-v2-serial-qualification/README.md) · [Installed simulator replay](../proof/padded-v2-serial-release-bound/README.md#apply-the-bound-to-an-installed-response-simulator)

The [candidate inventory](../proof/padded-x86-nitro/rebuild-2026-12-03/inventory.json)
identifies the rebuilt executable files, Qwen model, tokenizer, policy and
measurements alongside the strict controller fixture. In the finite read-pattern
replay, including a passive header deadline gives a maximum gap of 3/4 for the
deadline bit alone. A test of that bit together with the read pattern separates
the two finite laws with gap one. This leaves the original deployment and
installed-simulator laws to be qualified.
[Exact timing comparison](../proof/padded-x86-nitro/response-read-pilot/README.md#a-passive-deadline-and-the-read-pattern-together)

A public simulator calibrated on the seven historical rows improves the gap
on the four pilot rows to **1/2** for every single passive header deadline
together with the entire body-read pattern. A strict proof extends the bound
to any finite completed population with a qualified fraction of matched rows.
On the pilot, two deadline bits suffice to distinguish this simulator exactly.
[Construction, theorem and witness](../proof/padded-x86-nitro/response-read-pilot/README.md#a-public-simulator-for-the-joint-observation)

For an arbitrary distribution of completed exchanges, a separate public
simulator gives a **3/4** ceiling when the test sees whether the body read
split and whether the header met one passive deadline within a public
horizon. It needs no calibration runs. The ceiling is tight over all laws
on those two bits. [Distribution-free theorem and scope](../proof/padded-x86-nitro/response-read-pilot/README.md#distribution-free-bound-for-a-split-bit-and-a-passive-deadline)

A signed development stop on the rebuilt release now binds the returned
four-byte response header to the public padded format. At a matched raw
receive, the proof uses only the model's published frame shape to establish
the byte-value contribution is zero for every possible ciphertext body.
The comparison still charges unmatched publication, timing, and return
geometry. The release checker can replay the signed stop as an unsigned
timing sample for that ticket. [Timing receipt](../proof/padded-native-v2-header-return/timing.json) · [Header successor and hardware receipt](../proof/padded-native-v2-header-return/README.md)

A fresh Qwen development launch now has signed readiness, the original header
stop, and signed retirement on the same one-use lease. The release route and
timing checkers replayed the complete package. The signatures came from two
keys held by the development harness. This establishes the acquisition path
for one measured launch. Its weight under either original experiment remains
unknown. [Custody-backed launch replay](../proof/padded-native-v2-header-return/README.md#fresh-capture-with-signed-readiness-and-retirement)

## Checked components

V2 first targets one padded native x86 software profile. Its trusted launcher checks operator approval before private input, the producer retains a fixed workspace, and every admitted handler return reaches one addressed response attempt. [Scope, proof and replay](../proof/padded-admitted-dialogue/README.md)

V2 permits an addressed one-bit disclosure when the honest client finishes processing its prompt. The bit tells the simulator whether the client formed a request. The checked controller reproduces the original stock request decision and successor state at an enrolled, publicly routed honest cut once the bit arrives. Prompt contents, exact length and rejection reason remain private. The native check locates each ordinary completion cut. The release still needs timely delivery of that addressed event and an account of subsequent writes and stops. [Prompt acceptance rule](security-experiment-v2.md#prompt-acceptance) · [Request controller](../proof/padded-prompt-acceptance/README.md)

In the fixed single-session profile, one installed public request gate
can advance with the observed stream. Its state at a stopped prefix
determines whether the addressed selection should wait, attempt to send
the already formed request, or record refusal. The proof relates each qualified request cut
to the original application transition. Private prompt contents and local
response completion stay outside the gate input. [Streaming controller
and qualified request cuts](../proof/padded-v2-streaming-prompt-controller/README.md)

The serial request gate also has a Linux entry point that owns the enrolled
prompt pipe. On an addressed selection it makes at most one nonblocking
read, passes the returned bytes to the gate, and then obtains the stock
decision in the same call. For every enrolled 64-bit address, the parser
waits on every proper prefix of its notice. A completed prefix identifies
the original address and bit uniquely. The entry point establishes the
order of consumption and selection for its callers. Applying the result to a release still
requires establishing which pipe and entry point its simulator used and
accounting for host-visible waits and stops. A focused x86-64 build also
exercises this decision with the original publisher on local Linux pipes
under emulation. [Wire gate](../proof/padded-v2-prompt-wire-gate/README.md) ·
[x86-64 replay](../proof/padded-v2-prompt-wire-gate/x86/README.md)

At a qualified padded response selection, one public rule can choose
whether to attempt the addressed send. When it predicts whether the
protected source has a prepared wire record, the original and simulated
application transitions agree. A wrong prediction incurs the existing
first-discrepancy charge. If two environments give the rule identical
authorized inputs and the same random seed but produce opposite record
availability, the rule must miss at least one of those decisions.
Applying this result requires bounding the misses for the installed rule
under each claimed environment. [Public response decision](../proof/padded-v2-public-response-choice/README.md)

In the one-seat profile, the dispatch gate can keep seven Boolean
fields instead of scanning its earlier moves for each decision. The
checked implementation preserves the original ordering of launches,
requests, responses and returns, including a refused send that spends
its slot. Each gate decision and update takes bounded work independent
of the log length. The host policy, route selection and network
operations have separate costs. [Single-seat dispatcher](../proof/padded-v2-serial-dispatch-cost/README.md)

The checked serial controller combines that dispatcher with the one-shot
prompt gate and the public response threshold. Its executable step produces
the original selected move and determines the same attempt-journal update. The
public-history cache follows the original next state with at most one
append per step, including a physical socket return. The host can inspect
the whole prefix through a borrowed view. Constructing that view avoids
copying earlier payloads. An arbitrary host's work reading the view,
buffer growth and network delays still need their own accounting.
[Combined controller](../proof/padded-v2-serial-public-controller/README.md) ·
[Public history and cost](../proof/padded-v2-public-history-cost/README.md)

The signed timing replay can now credit an individually qualified pair
of original returns even if another occurrence of the same reply is
uncertain. The coupling must reproduce both original marginal weights
at every ticket index. Each credited edge must also reach the supported
child for that reply. This lets partial native timing evidence contribute
to the exterior bound while unresolved edges keep their original weight.
[Occurrence-level timing proof](../proof/padded-v2-occurrence-timing-coupling/README.md)

For a finite family of qualified environments, the same response rule can use
one threshold on its existing 64-bit random word. The replay chooses the
threshold that minimizes the largest weighted response-miss allowance across
the family. It uses each environment's original denominator, including stops
and unresolved rows. This choice requires the same original joint populations,
reached response decisions and row classifications at every candidate
threshold. [Threshold pricing and replay](../proof/padded-v2-response-risk-pricing/README.md)

For one fixed original setup and carried word, changing the threshold
preserves the execution prefix up to the first public response selection,
its selected address and the protected preparation available at that cut.
Thresholds
that make the same decision on that word also produce the same stopped
ballots and preserve the original continuation qualification. Consequently
one representative per decision pattern suffices when the comparison
includes all positive-weight original words across the claimed environments.
Runs that stop early or remain unresolved keep their words and weights.
[Original bounded execution under threshold changes](../proof/padded-v2-threshold-prefix/README.md)

An independent validation run can instead price the previously installed
threshold on populations qualified for that threshold alone. For the
always-enabled rule, a returning admitted encoder invocation provides a
positive preparation witness at the corresponding protected seat. This
reuses the original response decision across all encoded completion statuses.
Qualification still has to bind the invocation, address and queue state to
that selection. A host-visible byte return occurs at a separate cut.
[Returning response choice](../proof/padded-v2-returned-response-choice/README.md) ·
[Measured x86 request and response path](../proof/padded-x86-nitro/README.md#authenticated-request-to-model-response)

The bound can also use separate counts when paired response observations are
hard to qualify. At a reached response, every wrong decision has one negative
bit among the prediction and the actual preparation. Thus the original
weight of unresolved rows, negative predictions, and absent preparations
can be added to bound the weight of first discrepancies. The analogous bound
uses positive predictions and present preparations. Both require the same
original population, a matched prefix and coverage of any remaining discrepancy
after a correct response. These inequalities allow arbitrary dependence
between the random word, the reached history and the outcome. [Weighted response proof](../proof/padded-v2-response-risk/README.md)

The proof can credit continuations separately on the original weighted
occurrences. A wrong response decision incurs one charge at that decision.
After a correct decision the comparison resumes from the actual pair of
successor states, with the original remaining fuel. A certificate for
that continuation clears its occurrence weight. An uncertified
continuation retains its own weight. The same accounting bounds both
directions of the original stopped-vote difference.
[Response continuation proof](../proof/padded-v2-response-continuation/README.md)

For one selected host policy, terminal test and environment, a signed
release can now use this comparison to bound the gap between the
original real arm and the installed simulator. The reviewer must also
bound the difference between the release's reviewed ideal arm and the
alternate packet driver from which the simulator comparison starts.
The checker adds the three terms on each original host tape and clips
at one before averaging. [Release attachment and evidence requirements](../proof/padded-v2-serial-release-bound/README.md#apply-the-bound-to-an-installed-response-simulator)

The reviewer can qualify original stopped votes on each intermediate
arm separately. The checker derives a signed interval for their
acceptance difference, keeping each arm's original denominator and
reserving its full unresolved weight. It can then average signed
real-minus-installed intervals across the original host tapes. Opposite
effects can cancel for the same selected test. [Signed endpoint comparison](../proof/padded-v2-middle-vote-intervals/README.md)

The private environment may itself use randomness. Fixing its original
private tape determines its adaptive input and voting callbacks. The
host and simulator keep the same code, and each callback still acts on
its own reached history. Conditional bounds can then be averaged using
the original private tape probabilities. This uses each conditional
release's complete host-weighted interval. Applying the result requires
evidence that the conditional laws realize the original randomized
experiment. [Private environment proof](../proof/padded-v2-private-environment-mixture/README.md) ·
[Signed family replay](../proof/padded-v2-serial-release-bound/README.md#replay-a-randomized-private-environment)

On a fixed finite original trial population, one table of private
callback answers can reproduce a deterministic environment's stopped
votes on both the alternate driver and the installed simulator. It
needs only the queries reached on that population, including terminal
queries with the original private saved state and inbox. Partial
coverage on the simulator arm bounds the change of its vote by the
uncovered original weight. This private table gives the public host
and simulator no additional input. [Reached environment substitution](../proof/padded-v2-reached-environment/README.md)

A signed release can reuse a reference environment's checked comparison
under this rule. The reviewer binds the reference and target to the same
installed simulator and original joint trial law. The checker charges
uncovered simulator occurrences and separately requires a bound on how
the environment change affects the deployed real arm. Separately qualified
reference and target real votes can supply that bound even when the two
experiments have different original denominators. [Directed real-vote transfer](../proof/padded-v2-representative-real-transfer/README.md)

A second route uses a qualified comparison of the target real arm to the
target alternate packet driver. A reference trial earns credit when its
source and simulator votes agree and each driver's reached callbacks agree
across environments on that same trial. The remaining original trial
weight bounds the target alternate-to-simulator gap. This route needs
no estimate of how much the real arm changes between environments.
For the alternate driver alone, agreement on the reached private
consultations also preserves its stopped state. The same uncovered
weight therefore bounds every common Boolean test of that state at
once. The signed application comparison still uses its selected
terminal test. Both release routes preserve the existing leakage contract. [Source transfer theorem](../proof/padded-v2-source-environment-transfer/README.md) ·
[Signed environment replay](../proof/padded-v2-serial-release-bound/README.md#replay-a-randomized-private-environment)

V2 gives the trusted client one internal response completion event at successful local receipt write after authenticated decoding. Private delivery retains its own authorization and the service confirms independently after reading the matching receipt. This lets the client-side proof use one local cut even when the service remains pending or refuses. [Client completion rule](security-experiment-v2.md#trusted-client-response-completion)

For the fixed serial x86-64 V2 profile, the checked application theorem
gives a symbolic distinguishing bound under explicit platform, execution
law and conservative charge assumptions. A numerical claim about the
deployed client and enclave requires qualified values for those charges.
Release approval also requires a reviewed threshold. The
[conditional x86-64 theorem and assumption ledger](../proof/padded-v2-fixed-profile/README.md#conditional-x86-64-application-theorem)
state the exact bound and the evidence needed to apply it. The all-policy
result fixes the terminal test. A full V2 claim requires a single
efficient simulator for each adversary whose guarantee holds across
admitted environments and their tests, including tests using addressed
private deliveries. [Application target](security-experiment-v2.md#application-target-and-deployment-obligations)

The serial simulator can run its original host and controller using one
preallocated public history. A held action costs no additional host call.
The total fresh host calls in an original run are bounded by both the
fuel and the remaining input ticks. On the enrolled wire route, all
prompt chunks together cause at most 100 parser byte updates and one
delivered prompt notice. This reduces the resource evidence needed for
a fixed simulator across private environments. The enrolled deployment
must still justify the cost of each callback, capture, native I/O and
the timing of observable returns. [Integrated serial controller](../proof/padded-v2-reserved-serial-controller/README.md) ·
[Host call bound](../proof/padded-v2-serial-host-consult/README.md) ·
[Parser work bound](../proof/padded-v2-wire-byte-work/README.md) ·
[Notice delivery bound](../proof/padded-v2-enrolled-notice-count/README.md)

For the selected stock request cut, the checked ingress can poll the
enrolled source and deliver the first completed notice directly to the
installed seat before routing that action. It preserves the decoded bit
and the original typed decision, including refusal. Terminal read faults
prevent subsequent stock dispatch on that enrollment. The focused x86-64 replay
exercises the Linux adapter on real nonblocking pipe outcomes.
The exact deployment still needs original pipe custody and the observed
law of read timing and results. [Enrolled stock decision](../proof/padded-v2-enrolled-controller/README.md) ·
[x86-64 Linux pipe replay](../proof/padded-v2-enrolled-reader/x86/README.md)

On x86-64 Linux, the rebuilt integrated seat also runs both stock request bits
through the first routed response and a repeated selection. At a qualified
honest response cut, the controller agrees with the original source exactly
when its response slot is registered and its public threshold predicts protected
preparation. Bounding the probability of that agreement failing still requires
the original arm laws. [Native controller proof and pipe replay](../proof/padded-v2-enrolled-controller/x86/README.md)

One alternative for normalized optional-reply laws covers all terminal
tests at once. Compare the complete stopped journals on aligned original
ticket draws, including every addressed private delivery. The weighted
fraction of draws with different journals bounds every test's acceptance
gap. Applying this bound requires the original execution laws, agreement
with the original scorers at reached absences, and a qualified upper
bound on that fraction for the selected simulator and environments.
[All-test stopped-journal bound](../proof/padded-v2-terminal-view-bound/README.md)

Four development Nitro launches exercised the guarded serial capture.
One stopped with the full response received before any response forwarding.
One stopped while the admitted four-byte header receive was outstanding.
The collecting task was sampled in Linux `poll` at that cut. Two other
launches failed the relay binding check before enrollment. All four
attempts are retained. A timed receive endorsement still needs evidence
of the actual kernel receive entry. [Native stopped projections](../proof/padded-native-v2-hardware-stops/README.md)

For finite stopped laws whose original totals differ, certified lower
counts for a common complete terminal view can be normalized by each
arm's own total. The sum of the smaller normalized counts over distinct
views bounds the probability shared by the arms. Its complement bounds
every terminal test on their original stopped mixtures. Applying this
result to the deployment requires qualified original populations and
full-view identities on both arms. The signed release replay can now
read both original occurrence rosters, check resolved view identities,
and apply the tighter per-tape ceiling before averaging under the
original host law. [Partial terminal-view coverage](../proof/padded-v2-partial-view-laws/README.md) ·
[Signed application replay](../proof/padded-v2-serial-release-bound/README.md)

For the selected serial packet driver, changing only the final test
preserves every machine step and the complete timed journal, including
private deliveries. One licensed packet coverage proof can therefore
serve every journal test when an absent ticket scores the reached journal.
For a singleton worker, the total original weight of rows whose complete
journals differ bounds the packet contribution for all such tests.
[Selected driver and original packet rows](../proof/padded-v2-terminal-test-substitution/README.md)

The exact worst-case gap over finite terminal tests can also be obtained
by grouping original runs by their complete stopped views. Equal view
mass can cancel across differently ordered rows within the same host
tape. For an incomplete signed packet population, the release replay
credits only the overlap established in both arms and retains the full
original denominator. This gives a packet bound for every test under
the selected host policy. For the release's selected test, a separate
application report carries the improved packet price through both
original exterior and uncovered charges.
[Original packet distance and application bound](../proof/padded-v2-original-packet-view-distance/README.md) ·
[Signed packet replay](../proof/padded-v2-serial-release-bound/README.md)

The selected-policy application bound can now cover all terminal tests
when the original execution laws and the interpretation of their full
views are qualified across those tests. On each arm, the licensed packet
attachments must use the selected host tape, and the terminal scorer must
represent the authorized outcome at a reached absence. The signed release
replay requires these qualifications for both arms of each credited tape.
An unqualified tape keeps its full original weight at a gap ceiling of one.
A credited tape uses the full-journal packet price even when the original
Boolean test gives a lower one. [All-test application theorem](../proof/padded-v2-all-test-journal-application/README.md) ·
[Signed release qualifications](../proof/padded-v2-serial-release-bound/README.md)

For that fixed experiment, five assumed coverage ceilings of
`1/65,536` give an acceptance-probability gap of at most `5/65,536`.
If those ceilings apply to the reviewed model and each deployment arm
can lose at most `1/65,536` at one designated cut, the bound becomes
`7/65,536` on the same original host-tape distribution. Each arm can
designate its own cut, including enrollment. Both results require the
corresponding conditional laws and all other hypotheses of the fixed
profile. [Numerical theorem and strict replay](../proof/padded-v2-x86-coverage-corollary/README.md)

The release checker can now combine the five charges across all lawful
host policies for the selected terminal test. The signed review must
identify both original arm laws and their policy-wide coverage authority.
It caps each tape's allowance at one before averaging with the original
weights. For fixed traces, a public deadline rule can falsify a proposed
upper bound by witnessing a larger guaranteed gap on qualified real
and ideal populations.
[Complete release replay](../proof/padded-v2-serial-release-bound/README.md) ·
[Deadline witness](../proof/padded-v2-first-positive-interval-bound/README.md)

For the original terminal driver, one certificate for the allowed choices
at each covered cut now suffices to derive the native packet-coverage
premise for every lawful policy. It must preserve the actual cursor,
fuel, original ticket weights, successors and stop ballots. The proof
also identifies a limit of a source that offers a receipt before the
host chooses an operation. At a fresh cut with such a receipt, a lawful
Stop makes the original coverage test fail. [Verified arm coverage](../proof/padded-v2-all-policy-packet-coverage/README.md)

The receipt source can instead use the host's chosen operation at the
current public view. This lets one covered state admit both an explicit
Stop and a matching packet receipt with no public reply. The packet
case requires the original table and ballot to license that silent stop.
To apply the bound on x86, the modeled source must agree with the actual
source for each lawful policy and each host tape of positive weight.
The proof adds no host observation. The application theorem now derives
both arms' coverage from those local checks using one family of
certificates fixed before the policy is chosen. Original ballot counts,
exterior charges and numerical budgets remain explicit premises.
[Application theorem from local certificates](../proof/padded-v2-indexed-local-application/README.md)

For fixed deterministic packet tables, one replay can also bound the packet
term for every Boolean test of the full terminal journal. A row earns this
credit only when the two full journals agree at every reachable stop for
every allowed policy. Missing transitions and differing private replies
retain their original weight in this bound. Using it across deployment
tests requires the same typed transitions and stop semantics across those
tests. [Full terminal history theorem](../proof/padded-v2-full-history-packet-bound/README.md)

The release checker also constrains the probability of a designated native
receive outcome when original attachment weights are available. For each
arm it sums the weight of occurrences carrying a matching replayed cut and
allows the entire unverified remainder to have that outcome. A reviewed
law outside this interval is rejected. The inference requires the native
cut to classify the designated original occurrence. An archived receive
with unknown original weight still supplies no numerical rate.
[Native cut weights and signed rates](../proof/padded-v2-serial-release-bound/README.md)

For the selected terminal test, the packet gap for every lawful policy
is bounded by the original weight fraction of rows where some lawful
policy yields different ballots. A different policy can witness each
row. The signed release checker can plan uniform sampling of rows left
unclassified after existing evidence is replayed. It shows the projected
five-term bound if the proposed packet budget holds. Numerical use
requires qualified row classifications and the predeclared sampling law.
[Packet bound across policies](../proof/padded-v2-policy-disagreement-envelope/README.md) ·
[Finite residual sampling](../proof/padded-v2-residual-sampling/README.md)

For a target that must hold on every admitted host tape, the checked
five-term bound now gives the exact largest packet disagreement count
compatible with that target on each tape. The signed review can precommit
those separate caps at one joint false-approval risk. This lets the
release use fewer draws where the qualified exterior and uncovered costs
leave room, while identifying tapes where further packet sampling cannot
meet the target. [Integer packet allowance](../proof/padded-v2-packet-headroom/README.md) ·
[Worked fixed-profile example](../proof/padded-v2-fixed-profile/README.md#a-numerical-corollary-under-assumed-coverage)

When the target applies to the original weighted host-tape law, a single
signed packet-cap map can redistribute its allowance across tapes.
The checker finds the largest common integer cap floor that fits under
the original weights, including repeated tapes, and gives an explicit
joint map. A tape whose charge already saturates can sometimes skip all
packet draws. These predictions depend on the reviewed host-tape weights
and the qualifications for both arms.
[Original weighted target planning](../proof/padded-v2-serial-release-bound/README.md#choosing-caps-for-the-original-weighted-target)

Exact deployment weights for the host tapes are optional when the review
can qualify simultaneous probability intervals for one law common to both
experiments. Each named tape keeps its conditional all-policy ceiling, and
unreviewed tape mass receives a ceiling of one. The interval calculation
maximizes the weighted ceiling under those constraints. It still requires
the deployment's conditional execution laws and timing evidence on every
credited tape. [Host-tape uncertainty](../proof/padded-v2-host-law-intervals/README.md)

The execution tables may also serve as a reference model with a qualified
error bound. On each arm, an initial coupling and couplings at still-matched
history/action pairs bound the probability of divergence before the test.
Multiplying conditional survival bounds preserves adaptive scheduling,
stops and timing observations. The sum of the two arm losses transfers
the model's event-gap bound to the deployed experiment.
[Execution-law transfer](../proof/padded-v2-execution-law-transfer/README.md)

For a finite deployment-to-model graph, the checker can derive the
reachable matched histories under every registered action and compute
the arm's terminal agreement from the conditional outcome weights.
Immediate Stop and exhausted fuel use the selected ballots. A witness
can replay those ballots and complete and public histories through each
retained edge. [Finite execution graph](../proof/padded-v2-serial-release-bound/README.md#reachable-execution-graph)

A review can give simultaneous conditional probability lower bounds for
just the complete outcomes it has qualified. The graph keeps their
guaranteed shared mass and charges the entire remainder as potential
divergence. A route observer can separately endorse an individual deployed
return and bind its bytes, read ticket and clock observation to a reachable
edge. The observation supplies a witness for that occurrence. Inferring a
class probability still requires deployment evidence.
[Partial conditional laws and native edge replay](../proof/padded-v2-serial-release-bound/README.md#partial-conditional-laws)

For a finite weighted source, a reviewer can supply the full original
population and classify only the occurrences needed for the claimed
outcome lower bounds. Replay measures each class against the weight of
the entire conditional population. The original weights, population
coverage, and correctness of the supplied classifications remain
deployment assumptions. [Weighted occurrence qualification](../proof/padded-v2-serial-release-bound/README.md#lower-bounds-from-original-weighted-occurrences)

The release checker can replay a completed protected sampling transcript.
It verifies the precommitted rank and classifier signatures, maps each draw
to its original weighted unit and requires a passing classification on
every scheduled unit before reporting an all-pass result. The selector
supports direct ranks and fixed-width uniform words. Inferring a bound for
undrawn units requires the original sampling law, a single predeclared attempt
and sound classifications. Independently of the sampling law, each sound pass
certifies one distinct unit of original residual weight. Even a mixed campaign
can therefore tighten the application bound while charging every unclassified
unit in full. [Distinct pass proof](../proof/padded-v2-distinct-pass-credit/README.md)

A campaign may also precommit paired real and ideal
tables for individual rows. Successful replay for every allowed host action
removes the original residual weight of that row from the deterministic packet
charge, conditional on correspondence with the deployment. [Signed campaign replay](../proof/padded-v2-serial-release-bound/README.md#post-plan-campaign-replay)

Two fixed deadline tests on the archived x86 response clock give a necessary
condition on any proposed ideal timing law. If the real law has mass at least
`p` by the early deadline and mass at least `q` still without a positive
return at the late deadline, an ideal law that places all but `e` in a
13,973,443 ns band incurs a gap of at least `max(0, min(p,q) − e)`.
Using that lower bound for deployment requires the original masses and lawful
fixed-trace observations. On a two-time support shared across hidden inputs
with the same public view, a public ideal can minimize the worst timing-only
gap by sampling the midpoint of the smallest and largest real fast-return
probabilities. The resulting gap is half their spread when both extremes
are realized. The same upper bound applies when each of the two choices
draws from a common conditional law for the full observation. Using it for
an adaptive command requires the original conditional laws for that action,
including the successor relevant to later replies. [Public timing mixture](../proof/padded-v2-public-timing-mixture/README.md) · [Timing concentration proof](../proof/padded-v2-timing-concentration/README.md)

When the two arms' fast or slow conditional laws differ, a single-cut
certificate can charge those discrepancies in proportion to the mass
that both arms assign to that component. With real fast probability
`p`, public ideal probability `m`, and conditional errors `df, ds`,
the absolute gap is at most
`|p − m| + min(p,m) df + min(1−p,1−m) ds`.
One public mixing probability minimizes the worst value of this certificate
over a qualified interval of real probabilities for that view and action.
The finite evaluator also checks the exact distance on the supplied full
joint outcomes. [Approximate component laws](../proof/padded-v2-approximate-mixture/README.md) ·
[Public calibration](../proof/padded-v2-calibrated-mixture/README.md)

For multiple adaptive commands, a separate comparison checks the original
paired ticket columns. At each credited cut it counts tickets that yield
identical complete replies and supported successors under the action chosen
by the common host. Component-choice differences, absent replies and any
other uncertified tickets can consume the allowance. If a fraction `r[k]`
is retained for every allowed action at each supported cut with `k` steps
remaining, both directions of the terminal vote gap are at most
`1 − product(r[k])` across the remaining depths. This also covers a
host stop and each arm's original ballot on an absent reply. For example,
retaining at least 9/10 on each of two steps gives a ceiling of 19/100,
provided the second-step bound holds at every supported successor reached
after the first. This calculation uses conditional bounds at reached histories.
[Adaptive comparison with optional replies](../proof/padded-v2-adaptive-mixture/README.md)

Given qualified finite conditional tables, the protected preparer can now
construct a pairing and certify that it maximizes the total weight of
equal present replies reaching specified supported successors. The certificate
preserves each arm’s original occurrence weights even when rows repeat
or the two tables use different integer scales. Absences keep their actual
successors and terminal ballots. Maximizing local supported weight is
sufficient to maximize local continuation credit when eligibility includes
the timing exclusions and all credited children have equal reserve. [Transport certificate](../proof/padded-v2-transport-cut/README.md) ·
[Original ticket columns](../proof/padded-v2-transport-columns/README.md)

For the signed optional-ticket path, each eligible reply has one successor
per arm. The preparer therefore attains the marginal minimum for each
eligible reply simultaneously. Weighting each minimum by its child's own
reserve and taking the worst allowed action bottom-up gives the optimum
reserve available on that fixed graph, even with unequal child reserves.
With the original denominators, tape weights, packet cap and uncovered
charges fixed, a higher qualified root reserve lowers the raw exterior
loss by exactly the additional retained fraction. Clipping at one can
mask that improvement. The weighted bound and the maximum over positive
tapes can only decrease or stay equal. Original timing and successor
qualification remain necessary. [Reply reserves](../proof/padded-v2-reply-reserves/README.md) ·
[Finite branch optimum](../proof/padded-v2-branch-reserve-optimum/README.md)

A signed all-policy replay can use the actual reserve earned by the
submitted branch on its authorized roots. This can tighten the five-term
application ceiling when the submitted price claimed less credit. It
uses the same two original execution laws, packet population, host
strategy and tape weights. Root authorization and timing exclusions are
applied before either arm receives the extra credit.
[Audited exterior theorem](../proof/padded-v2-audited-exterior/README.md) ·
[Signed release calculation](../proof/padded-v2-serial-release-bound/README.md)

The protected preparer can derive each action’s timing exclusions from the
original occurrence columns and replay the resulting branch before signing.
The proposed timing statement binds to the digest of that branch.
[Timing-aware preparation](../proof/padded-v2-reply-reserves/TIMING.md)

The V2 bound fixes any admissible adaptive host strategy and compares its
two executions with the same host tape. Per-command conditional reply
allowances give a bound for all such policies. This avoids estimating
frequencies of host-selected actions while retaining charges for timing,
pending reads, other return differences and addressed private replies.
[Common host strategy](security-experiment-v2.md#common-adaptive-host-strategy)

The first fixed x86-64 Nitro profile requires a witnessed gate with one
enrolled session per run and one outstanding boundary operation. A
failure or interruption retires the session and preserves the reached
prefix. The protected review binds the
exact stopped socket records to the selected enrollment. For a committed
response read, a downstream check attaches the signed return to the
current modeled lane and carries the original return samples through to the
typed observation. Exclusive route ownership and the real and ideal
native laws still need deployment evidence.
[Serial scope](../proof/padded-v2-serial-profile/README.md) ·
[Signed return cut](../proof/padded-native-v2-signed-return-cut/README.md)

For adaptive raw-byte sessions the checked simulator uses one installed program and seed law per adversary. When a source row and this simulator take the same legal move, the application comparison checks their next state. Its first-difference charge retains unsupported and stopped rows. The relay captures establish what prior bytes could supply 28 archived packet-phase sends. Extending that bridge to the deployed observer requires same-connection peer reads, the original enrolled session and a law for all reached cuts. [Common simulator](../proof/padded-raw-common-simulator/README.md) · [Captured disclosures](../proof/padded-captured-disclosures/README.md)

The first Noise extraction charge now separates decisional DH for the selected group and exponent sampler from fixed-public-salt HMAC extraction on the declared independent reference law. An ordinary secret-key PRF bound alone does not imply the latter. The replacement keeps both arms, the existing expansion charges and the stopped application’s worker weighting. A numerical deployment bound requires estimates for those precise distributions and challenger costs. [Noise extraction and worker fee](../proof/padded-public-salt-extract/README.md)

Two successive non-debug x86 Nitro services each consumed and returned 4,620 MiB of observed hugepage capacity. The checked overlap bound depends on how many physical pages changed identity between grants. A third signed launch reached the parent kernel’s direct memory-region cleanup call. The checked machine code requires a nonnegative slot-free device reply on this path. [Parent driver proof](../proof/padded-x86-nitro/README.md#when-the-parent-driver-releases-an-enclave-slot) Applying the custody theorem to these grants still requires evidence of per-generation platform release and sanitization. [Capacity observations and proof](../proof/padded-x86-nitro/README.md#capacity-across-successive-non-debug-launches)

**V3 bounded oblivious inference.** For the instruction-count observer, the checked two-arm theorem combines the two attested handshakes, four encrypted packets, and joined host/guest counts. Its deployment bound depends on physical coverage, ideal-view agreement and primitive advantages. The full timing and address-observation target remains open. [V3 experiment](security-experiment-v3.md) · [Conditional application theorem](../proof/v3-attested-key-law/README.md#shared-source-and-retirement-coverage) · [Archived length experiment](security-experiment-v3-length-archived.md)

**Padded protocol candidate.** A complete exchange uses a 16,425-byte request frame, a 61,474-byte response frame and a 36-byte receipt, totaling 77,935 application bytes after the handshake. The encrypted records carry the true payload lengths. The public caps fix the wire widths for every permitted payload. An observer can still see which frames start, how many bytes arrive before a stop and when they arrive. Both endpoints authenticate the caps and format. The staged service's sealed response is authorized for the authenticated request and the reached producer weights. The local Qwen3 run returned its reference answer. [Model authorization](../proof/padded-model-response/README.md) · [Profile binding](../proof/padded-profile-binding/README.md)

For the rebuilt service in the measured successor EIF, the request-read and response-write loops preserve the remaining byte count across positive short returns. The checked instructions cover all legal offsets and adapter returns at those three loop boundaries. [Successor native I/O proof](../proof/padded-cancellation-successor/README.md#native-stream-loop-transitions) The executable source adapter now preserves a single outstanding ticket across partial returns and arbitrary interleavings on a fixed set of bound streams. It exposes the returned bytes and allows one logical completion. The application observer can now base its next poll or stop on the bytes of a partial return. Its source-level work trace includes reached callbacks and fragment bytes. Binding successive tickets to deployed streams and justifying their joint return laws remain open. [Byte-aware application observer](../proof/padded-raw-history/README.md) [Original-demand refinement](../proof/padded-original-demand/README.md) The retained client’s private copy also requires local success of the 36-byte receipt write after the packet opens and unpacks. [Client delivery gates](../proof/padded-cancellation-successor/io-evidence.json)

For a finite enrollment law and a fixed byte-aware policy, the stopped source
acceptance gap is bounded by the packet testers’ primitive charge plus the
probability of a missing or unequal stopped cut on each arm. Each endpoint
uses its own published frames, and unsupported source runs retain their
actual vote. Obtaining a numerical release bound requires the native source
marginals, primitive ceilings, and bounds on both discrepancy probabilities.
[Partial-read application theorem](../proof/padded-raw-application/README.md)

Unsigned ARM64 client and service candidates now route the stock binary entry points through padded application frames. The development archive identifies the original binaries separately. A native build of the same staged protocol source passed a signed Qwen exchange through the two application adapters. A local QEMU run exercised the ARM64 client through peer EOF after its challenge. [Candidate build and scope](../proof/padded-arm64/README.md) · [Service handshake](../proof/padded-service-handshake/README.md) · [Client exchange](../proof/padded-client-exchange/README.md) · [Routed model replay](../proof/padded-routed-replay/README.md)

The development ARM64 EIF now contains the measured padded service, the pinned Qwen model and the candidate manifest. Two assemblies reproduced the same SHA-256, and Nitro CLI and the independent byte verifier agreed on PCR0–PCR2. The padded verifier checks its selected configuration digest, client challenge and AWS signature. The offline padded package checker can bind a supplied signed receipt, approved signer and policy digests, trusted client and actual measured EIF components to these proof inputs. A separate padded x86 development build completed a fresh non-debug Nitro run with the retained ARM64 client. Its signed report matched the running enclave ID, challenge and measured policy. The artifact selector can verify an operator signature over this x86 EIF, retained ARM64 client, x86 relay and witnessed policy. Operator approval of the release remains outstanding. [x86 release selection](../proof/padded-signed-package/README.md#selecting-the-witnessed-x86-service) [Hardware run and replay](../proof/padded-x86-nitro/README.md) [Signed package check](../proof/padded-signed-package/README.md) [EIF and PCRs](../proof/padded-arm64-eif/README.md) · [Padded offer verifier](../proof/padded-packaged-offer/README.md) · [Unsigned release inputs](../tee/release/PADDED-INPUTS.md)

On the measured x86 service's AVX2 path, the single-block ChaCha20 routine implements the twenty rounds for arbitrary input words. Both linked Snow paths use the first 32 bytes of block zero as the Poly1305 one-time key. For every such key, the measured AVX2 constructor stores the additive key, the clamped multiplier and its square modulo 2¹³⁰ − 5. Its empty-message tag equals the additive key. For five 27-bit limbs encoding an accumulator below twice the prime, the measured tag-writing path reduces the value and adds the 128-bit key correctly. Both four-block paths prepare the correct group multiplier, preserve the lane recurrence and combine the lanes with the correct powers of the key. The tail kernels process the remaining full and preformatted partial blocks. Together these checks establish the Poly1305 tag for arbitrary messages at the AVX2 backend interface. The detached encrypt and decrypt length-block sites pass two little-endian length words, forward the resulting state and receive the sixteen tag bytes. Both detached methods absorb associated data and ciphertext in order with the specified zero padding. Decryption enters the payload cipher exactly when all sixteen supplied tag bytes match. On normal return Snow reports the payload length for a match and its decrypt error for a mismatch. The measured AVX2 payload path starts at counter one and applies the ChaCha20 keystream to all whole blocks and the final fragment for lengths through 274,877,906,816 bytes. The linked x86 memcpy used by both Snow adapters copies exactly the requested bytes between valid disjoint slices under the System V ABI. On a successful seal with sufficient output space, Snow appends the computed sixteen-byte tag to the ciphertext and returns the combined length. For stopped receipt histories, the application theorem now computes the two model distributions directly from the packet runs. It compares these against separately weighted real and ideal deployment histories, using the feasible receipt outcomes for each stream. A release bound still requires the actual real and ideal history laws, the remaining native primitive correspondence, and resource-bounded primitive advantages. [Measured primitive](../proof/padded-x86-nitro/README.md#measured-chacha20-block-and-poly1305-key-derivation) · [Poly1305 initialization](../proof/padded-x86-nitro/README.md#measured-poly1305-initialization) · [AEAD inputs and decision](../proof/padded-x86-nitro/README.md#measured-detached-aead-input-and-tag-decision) · [Bulk payload proof](../proof/padded-x86-nitro/README.md#measured-bulk-chacha20-payload-transform) · [History comparison](../proof/padded-x86-nitro/README.md#separate-laws-for-complete-observer-histories)

On the measured x86 service's cached SHA-NI path, the block compression routine implements the SHA-256 message schedule, two-round instruction sequence and chaining update for arbitrary valid block slices. The proof assumes the processor implements the specified SHA instructions. The measured one-shot entry used for configuration, deployment and channel binding now has a check from input bytes through padding and digest serialization for every valid byte length below 2⁶¹. Snow's incremental hash methods also retain the correct suffix across calls, emit the digest of the concatenated inputs, and reset the context for reuse. The fixed-profile HMAC and Split instructions now connect that interface to both traffic keys and their initiator and responder assignments. Both measured handshake routines now have checks from the public-key and DH call boundaries through key mixing, flight authentication and the committed transcript. Sixteen native two-flight exchanges matched independently calculated packets, states and traffic keys. [Handshake flights](../proof/padded-x86-nitro/README.md#measured-noise-handshake-flights) · [Noise HMAC and Split](../proof/padded-x86-nitro/README.md#measured-noise-hmac-and-split) · [Incremental SHA-256](../proof/padded-x86-nitro/README.md#measured-incremental-sha-256-in-snow) · [Measured SHA-256 compression](../proof/padded-x86-nitro/README.md#measured-sha-256-block-compression) · [One-shot digest](../proof/padded-x86-nitro/README.md#measured-one-shot-sha-256-digest)

For the x86 handshake, the instruction check now derives the ChaCha20, Poly1305 and SHA-256 cache values from CPUID and, for AVX2, XCR0. It checks the first callers' argument handling on enabled and disabled outcomes. Sixteen native exchanges on the replay host matched independent computations starting with a fresh image. A non-debug diagnostic launch with the same service bootstrap and parent CPU assignments returned an NSM-signed observation of the required features on both guest vCPUs. Applying it to the recorded service launch assumes stable feature exposure across the two launches. [Guest CPU witness](../proof/padded-x86-nitro/cpu-witness/README.md) [Feature selection and assumptions](../proof/padded-x86-nitro/README.md#cpu-selection-on-the-first-noise-exchange)

For the measured x86 responder, the worker constructs the Nitro randomness, X25519, SHA-256 and ChaChaPoly providers. On successful initialization, the four object pointers and their method tables reach static key generation and both flight routines. The responder passes the updated handshake state to Split and returns its two oriented keys and provider handles in a fresh channel. The measured padded record call sites use the receive key for opening and the send key for sealing, each at nonce zero with empty associated data. The record codec checks the length, role, response identifier, status and zero padding. [Application transport check](../proof/padded-x86-nitro/README.md#application-traffic-after-the-measured-handshake) The initial chaining key is the 32-byte protocol name. The transcript hashes that name with the deployment binding, then hashes the result with the responder's static public key. These checks use the successful device, allocator, I/O and helper contracts. [Provider construction and handoff](../proof/padded-x86-nitro/README.md#responder-randomness-and-the-application-comparison)

On the measured x86 worker, an accepted request supplies the producer with the record body and the cap-sized response buffer. The producer passes the validated prompt and token limit to the bounded inference call. The worker encodes the returned status and byte count, retains the authenticated request identifier and channel, and passes the resulting record to sealing. Service confirmation checks a complete 32-byte receipt against SHA-256 of the retained response ciphertext on the same stream. Short reads and interruptions preserve progress, and a terminal error or EOF during either read refuses confirmation. [Receipt proof](../proof/padded-x86-nitro/README.md#service-receipt-confirmation) This correspondence uses the UTF-8 and model inference contracts. [Worker and response proof](../proof/padded-x86-nitro/README.md#authenticated-request-to-model-response)

For the measured x86 X25519 adapters, the instruction checker verifies scalar clamping, peer-coordinate forwarding, return of the multiplication output and clearing of the provider's private bytes. It also verifies Montgomery coordinate decoding, initial projective points, the full 255-bit iteration order, and projective point selection at each round and before inversion. The affine conversion composes the field operations into the required inversion exponent and final product. The measured encoder reduces arbitrary unsigned 64-bit limbs to the canonical 32-byte coordinate. The measured five-limb field multiplier implements multiplication modulo 2²⁵⁵ − 19 for limbs below 2⁵⁴ in disjoint buffers. The repeated-squaring and differential-round proofs now preserve the limb bounds across all 255 iterations. The bounded affine replay checks the buffers and limb widths at each field call. Together these checks establish the variable-base ladder recurrence and coordinate encoding. On the public-key path, the measured wrapper supplies the Edwards base point, and the cached AVX2 backend consumes the 64 signed radix-16 digits in order. For that base point, the measured table contains the first eight Edwards multiples with the required signed-lookup bounds. The window addition and four-doubling instructions have checked formulas and operand bounds. The two packed field helpers now satisfy those arithmetic and output-bound contracts for every admitted input. The window recurrence and final Montgomery projection therefore implement clamped fixed-base X25519 on the qualified AVX2 path. The cold dispatcher selects it when the required processor and OS vector-state features are present. [Measured X25519 adapters](../proof/padded-x86-nitro/README.md#measured-x25519-adapters) · [Affine conversion and field encoding](../proof/padded-x86-nitro/README.md#measured-x25519-affine-conversion) · [Field multiplication](../proof/padded-x86-nitro/README.md#measured-x25519-field-multiplication) · [Repeated squaring and the ladder round](../proof/padded-x86-nitro/README.md#measured-x25519-repeated-squaring-and-ladder-round) · [Public-key windows and signed lookup](../proof/padded-x86-nitro/README.md#measured-x25519-public-key-windows) · [Edwards table and window arithmetic](../proof/padded-x86-nitro/README.md#measured-edwards-table-and-window-arithmetic) · [AVX2 field arithmetic and public-key derivation](../proof/padded-x86-nitro/README.md#measured-avx2-field-arithmetic-and-public-key-derivation)

In a non-debug x86 Nitro session, the selected client returned its private result after emitting all 36 receipt bytes. The relay forwarded 35 bytes to the addressed enclave connection, then half-closed it. Under ordered stream delivery, the measured service could only refuse confirmation if its read returned. The guest return itself was unobserved. For a tester asking whether this guest confirmed, the receipt decision adds zero to the stopped-history discrepancy bound. The bound also covers multiple outstanding receipts and testers that distinguish a pending read from a refusal. [Application probability bound](../proof/padded-x86-nitro/README.md#receipt-outcomes-in-the-stopped-application-bound) [Joint stopped-receipt evidence](../proof/padded-x86-nitro/README.md#client-delivery-with-an-incomplete-service-receipt)

A weighted stopped history may now leave its guest receipt returns unknown. The application theorem computes the minimum and maximum acceptance counts over compatible joint outcomes for a fixed test, and compares the resulting interval with the two packet experiments. A vote using only public history has the same count at both endpoints. Applying the theorem still requires calibrated real and ideal history weights, including the other observable events available to that test. [Release bound and native peer replay](../proof/padded-x86-nitro/README.md#release-bounds-with-unobserved-guest-returns)

In a signed non-debug x86 session, Nitro CLI still reported the selected enclave as running at each of 98 observations after the client and relay exited. The last observation began more than 30 seconds after polling started. Both parent hugepage pools remained fully allocated at the sampled cuts. A separate parent command then terminated the enclave. For deployment custody accounting, this run rules out treating client completion as immediate disappearance from the parent’s enclave list. The measured guest kernel routes a permitted initial-namespace poweroff to halt when it has neither a poweroff notifier nor a legacy hook. The linked halt path can stop the current CPU in a halt loop. Two separately attested diagnostic boots with the same bootstrap reported that ACPI was disabled. The measured disabled path returns before registering the ACPI poweroff handler. Applying those observations to the service requires stable boot behavior and accounting for other changes to the runtime handler state. [Signed ACPI observations](../proof/padded-x86-nitro/poweroff-witness/README.md) Page sanitization before reassignment remains a platform premise. [Guest kernel dispatch](../proof/padded-x86-nitro/README.md#how-the-guest-handles-the-supervisors-poweroff-request) · [Measured post-request lifetime](../proof/padded-x86-nitro/README.md#enclave-state-after-the-client-and-relay-exit)

A short request suppresses handler invocation and response writes. A short response suppresses the client receipt and private release. A failed client flush can suppress private delivery even when the service confirms a complete receipt. On the two unsigned ARM64 candidates, the binary checker verifies the send widths and outer headers. It also follows the client's stopped response read into cleanup before receipt delivery. [Local half-closes](../proof/padded-session-replay/README.md) · [Receipt refusal](../proof/padded-receipt-read/README.md) · [ARM64 inspection](../proof/padded-arm64-observation/README.md)

For a strict partial read, the endpoint log projects from the packet game's framed ciphertext. A public reader can also decide whether to continue after each observed byte. With two independent fresh traffic keys, a common continuation may use the first observation to choose or suppress a second send. The difference in joint acceptance probabilities is bounded by four ChaCha20 full-block PRF terms under the stated finite caller and key laws. The two arms may expose different ciphertexts. [Endpoint projection](../proof/padded-prefix-tester/README.md) · [Adaptive reader](../proof/padded-adaptive-read/README.md) · [Two-send reduction](../proof/padded-duplex-privacy/README.md) · [Work at the padded caps](../proof/padded-packet-work/README.md)

For one honest Noise NK start, the comparison now builds both flight packets and derives both traffic keys on each application arm. Its finite sampling law models three independent raw secrets. Each permitted clamped scalar has 32 raw representatives. The comparison charges one direct DH extraction and one HMAC expansion per arm, then the second DH mix, key split and application sends. For each successful source start satisfying the provider correspondence, the three raw seeds identify the weighted row with exactly those two flight packets and the same application vote. The public continuation can react to the first application frame. Applying the bound to a completed connection requires the peer to receive and accept the matching flights. The staged service accepts one connection per worker. Each worker that passes its nonce and configuration checks attempts a new responder static key draw. The worker attempts its ephemeral draw only after authenticating the first flight. A failed draw also consumes its position in the call history. In the two unsigned ARM64 executables, the client uses Linux randomness and the service uses the Nitro Security Module. The linked checks identify 32-byte consumers, progress through short fills, and the return paths after failure. For any bounded sequence of successive workers, two reserved independent tickets per launch give the same ordered call-history distribution as consuming tickets on demand, including failed attempts. Hardware randomness and its independence across launches remain assumptions. [Direct first-flight target](../proof/padded-direct-odh/README.md) · [Exponent sampling](../proof/padded-exponent-sampling/README.md) · [Handshake-to-traffic bound](../proof/padded-odh-traffic/README.md) · [Source seed correspondence](../proof/padded-sampled-handshake/README.md) · [Service draw order](../proof/padded-service-draws/README.md) · [ARM64 entropy paths](../proof/padded-entropy-provider/README.md) · [On-demand draw law](../proof/padded-service-tapes/README.md)

For the same honest start, the observer can stop before an offer, reject a complete offer or stop after any visible prefix of the offer or either flight. The comparison keeps those trials at their original sampling weights. It enters the application only after approval and two complete flights. For each framed 48-byte flight the source reader returns an I/O error at cuts of 0 through 51 bytes and succeeds at 52 bytes. On an actual offer-read or approval failure, the staged client has written only the 36-byte challenge. A first Noise write requires approval of the exact bytes received under that challenge and policy. A failed write with zero visible bytes can have the same public trace as refusal. The V2 relay log identifies the addressed offer and its nonce. If the scheduled socket supplies exactly the selected prefix, the client reader reproduces the modeled observation. The deployed routing, verifier decisions and their probabilities remain open. [Stopped comparison](../proof/padded-stopped-handshake-game/README.md) · [Source read and native replay](../proof/padded-handshake-read/README.md) · [Client offer failures](../proof/padded-offer-stop/README.md) · [Addressed offer projection](../proof/padded-addressed-offer/README.md)

For two successive honest worker launches, the second challenge, stopping decisions and application policy may depend on the first launch’s recorded handshake prefixes and application frames. The computational comparison preserves the caller weights and charges both launches. It assumes independent launch randomness. One interleaving also has a checked bound. After A emits its request, B can use that public prefix to choose its behavior. B’s observed transcript then determines whether A emits its selected response under its original response key. In two local TCP replays, an 11-byte read in B suppressed A’s response, while a full read allowed A to send all 61,474 bytes and release the result. The socket-prefix proof now recovers B’s read count and the resume decision in both replays. A content-sensitive test of B’s short read also requires the actual bytes in order. In the unsigned ARM64 service an 11-byte positive read requests the remaining 16,414 bytes. EOF stops the worker before opening the request or invoking the handler. Arbitrary overlapping I/O, receipts and private deliveries still require a joint execution law. [Two-launch comparison](../proof/padded-two-starts/README.md) · [Suspended response](../proof/padded-interleaved-starts/README.md) · [B’s service read](../proof/padded-interleaved-prefix/README.md) · [ARM64 read loop](../proof/padded-service-request-read/README.md)

The numerical bound now covers any finite roster of independently sampled workers. Each launch’s binding and policy can depend on earlier worker views. An addressed reader can interleave reads across the roster, stop, and resume at each address’s saved offset. The finite mixture preserves the initial probabilities even when different rosters have different sampling masses. The executable observer replayed 21 addressed reads against five phases from each of three locally signed TCP sessions. Those reads operated on the captured transcripts. Matching live scheduling, side observations and private delivery to the experiment remains necessary. [Roster bound](../proof/padded-worker-population/README.md) · [TCP replay](../proof/padded-worker-population/captured-evidence.json)

An adaptive host can read directly from an enrolled seat and obtain the eager generator’s reply and successor throughout each ready interval. For mixed honest and corrupt rosters, the cryptographic fee counts honest workers, and the induced tester pays for corrupt callbacks and repeated queries. One bounded-retry theorem now uses the complete history of waits, corrupt outputs and private replies for the final decision. The host receives the public projection, and the environment can choose its next input from its own replies. Applying the bound requires the release-specific registration and failure laws and the induced tester budgets. [Mixed application theorem](../proof/padded-mixed-wait-application/README.md) [Online registry reads](../proof/padded-online-registry-reads/README.md) · [Mixed rosters](../proof/padded-mixed-roster/README.md)

A checked Linux TCP controller keeps one outstanding read per worker across repeated polls. The host may stop with a read outstanding. The transfer-count proof also gives the exact feasible range of kernel acceptance counts at every consistent cut in its ordered model. It checks jointly feasible counts on four directions for each of six recorded interruption cases. A separate terminal-read proof binds the actual ticket to the enrolled reader, its epoch and its retained byte range. [Terminal-read proof](../proof/padded-terminal-registry-read/README.md) Exact kernel acceptance times and the release’s distribution of waits still require physical evidence. [Outstanding reads](../proof/padded-outstanding-read/README.md) · [Transfer-count proof](../proof/padded-transfer-frontier/README.md)

For the ARM64 relay observations, the returned-call prefix at every selected
deadline now has an exact feasibility test under the recorded clock brackets.
A single ordered assignment must explain all deadlines together. On paired
trials with matching call values, the allowed ranges bound the contribution
of these observations to a tester’s acceptance gap. Three development pairs
supply checked brackets and returned bytes. Their frequency in the release
experiment and other timing and access observations remain open.
[Deadline theorem and hardware replay](../proof/padded-relay-deadlines/README.md)

The scheduler can now launch workers on demand between reads. A launch preserves each existing worker’s read offset. The next worker’s policy may depend on the log visible at launch. The V2 joint experiment also has a bound for a public reader on an already chosen roster. Its acceptance gap includes the roster charge and the probability of a first discrepancy on each side. Applying it requires couplings with the actual trials. [On-demand launches](../proof/padded-worker-population/online.rs) · [V2 comparison](../proof/padded-roster-v2/README.md)

The padded schedule now combines launches, partial reads, receipt transfers, private polls and deferred confirmations in one V2 history. Receipt processing uses exactly the request and response bytes already read on that worker. The environment can use its private delivery when choosing the next signal. A live TCP replay checked 22 actions on two enrolled clients. B received its own private result before A, then the services confirmed in the opposite order. Positive short ARM64 request reads advance only by the returned count, and an interrupted call preserves the offset. Applying the comparison to a release requires matching the actual distribution and order of calls, including pending operations and permitted timing and access observations. [Joined V2 comparison](../proof/padded-joint-schedule/APPLICATION.md) · [Live TCP replay](../proof/padded-joint-schedule/REPLAY.md) · [ARM64 fragment correspondence](../proof/padded-joint-schedule/FRAGMENTS.md)

The V2 construction now enumerates the finite weighted worker population, including unused tickets. For the ideal schedule initialized with the same protected queue, the first discrepancy must be an addressed public read. Until that point, private deliveries agree for every adaptive environment. The outstanding ideal-side quantity is the weighted probability of reaching a different read answer with a concrete permitted generator. On the real side, the selected ARM64 receipt gate hashes the original ciphertext and returns the decoded result only after both TCP write loops complete. [Explicit application bound](../proof/padded-joint-schedule/BOUND.md) · [Weighted trial construction](../proof/padded-joint-schedule/POPULATION.md) · [First differing read](../proof/padded-joint-schedule/NETWORK-IDEAL.md) · [ARM64 receipt gate](../proof/padded-client-receipt-gate/README.md)

The native x86 client checks the authenticated record’s header, length and padding, hashes the ciphertext, and writes a framed receipt. Once both receipt writes complete, it places a private copy of the record and its status in the caller’s result slot. A zero-byte receipt-body write instead clears the decoded record and reaches failure. Under the allocation, copy, hash and I/O contracts, the accepted result survives ordinary cleanup. The epilogue clears its four plaintext workspaces, releases six temporary allocations and restores the caller frame. At the ordinary return PC, the caller clears its encoded request and writes only a completed response’s body through a duplicate of stdout. The remaining output binding identifies the deployment’s stdout recipient with the private observer. [Native caller and output](../proof/padded-x86-nitro/native-client-output.json) [Native x86 return path](../proof/padded-x86-nitro/native-request-seal.json)

For the padded candidate, the simulator can determine several addressed read answers from the public socket table. Zero-budget, missing-worker, finished-worker and recognized application frame-end reads contribute zero first-difference weight for this generator. Every remaining ideal charge identifies its worker and phase. For a matched session with successful primitive calls, the two endpoints also generate the alternate request and response at the fixed public capacities. A full bound still needs the distribution of the remaining reads, including stops and failures. [Public reader](../proof/padded-simulator-reader/README.md) · [First-difference accounting](../proof/padded-simulator-loss/README.md) · [Alternate application frames](../proof/padded-simulator-traffic/README.md)

The single-port simulator now uses one restricted interface for issue and fragment operations across all five phases. It preserves the complete bounded joint history on a worker row when the reached issuer and fragment returns correspond to that row. The accepted Noise handshake supplies the enrolled endpoints and approved caps for the subsequent padded exchange. For a certified subset of rows, the application bound charges at most the weight of the uncertified rows on the ideal side. The V2 shared responder's authority ends at the handshake reply. To instantiate this abstract port, each phase-three request fragment must come from bytes emitted by the enrolled client, and each phase-four response fragment from bytes emitted by the protected continuation. Both reads must preserve responder state and consume zero additional shared-responder calls. The release also needs a justified joint law to assign weights to the reached operations. [Single-port schedule](../proof/padded-simulator-port/README.md) · [Endpoint handoff](../proof/padded-simulator-session/README.md) · [Weighted application bound](../proof/padded-simulator-port-bound/README.md)

The selected ARM64 client can return success on the final response byte while the connection stays open. The framed schedule records a later empty read after an exact fill. Relating receipt activation and visible timing across these two events is a remaining deployment obligation. Eight local QEMU cases checked the linked response reader, including both saved worker frames and EOF one byte short. [ARM64 response reader and replay](../proof/padded-client-response-read/README.md)

For the early-receipt model, the loss from that ordering difference equals the total weight of runs that reach a fresh registered receipt activation before the observer’s end probe. An actual deployment must also account for differences from the early model. On the ideal side, a two-launch schedule with one addressed offer read per worker now certifies every supported row under the reached issuer and nonce correspondence. [Receipt-order bound](../proof/padded-exact-fill-bound/README.md) · [Two-worker offer certificate](../proof/padded-port-offer-certificate/README.md)

The eager simulator reuses the addressed public response cursor to recognize a complete frame and accept a receipt activation before the end probe. This removes the separate early-receipt charge for that simulator. The bounded-retry application theorem counts unsuccessful entropy tapes in the same denominator as successful ones and charges a failed tape once when its two tests disagree. Real-side discrepancies, differing alternate-arm reads, and the cryptographic comparison still require bounds for the selected release. [Eager history theorem](../proof/padded-eager-simulator/README.md) · [Retry application bound](../proof/padded-retry-application/README.md)

A finite sampler can now construct both exterior laws by choosing a uniform rank and using its weighted worker row for the initial state and complete tape. The theorem counts out-of-range draws as failed trials and keeps them in the denominator. Matching these constructed laws to hardware draws, failures and scheduling remains necessary. [Trial sampler and attempted-run bound](../proof/padded-trial-sampler/README.md)

Six AArch64 loopback runs interrupted either client after 3, 4 or 61,473 response bytes. In each run only the surviving client delivered its own result, and its service confirmed the matching receipt. A fresh x86-64 run reproduced all six outcomes. The selected ARM64 service’s linked receipt checker also rejected a 35-byte receipt at EOF and accepted it when the correct final byte arrived. [Interruption replay](../proof/padded-vm2-interruptions/README.md) · [Selected service checker](../proof/padded-service-receipt-read/README.md)

The verified socket pool runs one addressed operation at a time and leaves the service's receipt read independently schedulable. At request transfer, failed writes, failed flushes and short service reads have separate call labels. A failed write can expose all 16,425 request bytes and still stop this driver before handler invocation. When both socket histories follow a specified public stopping policy, the observer recovers the bytes actually exposed and the distinct endpoint call results for each interrupted request. Seven interrupted TCP runs checked the protected handler stayed idle, and one honest run delivered its result. A separate eight-session loopback test exercised reordered operations and both directions of the distinction between private release and service confirmation. When the client wrote all 36 receipt bytes and its flush failed, the service confirmed and the client withheld the result. When the client released the result but the service read only 35 bytes, confirmation failed. [Request interruption](../proof/padded-socket-request-stop/README.md) · [Public request observer](../proof/padded-request-stop-observer/README.md) · [Socket completion proof](../proof/padded-socket-completion/README.md) · [Local TCP outcomes](../proof/padded-socket-completion/native-evidence.json)

The fixed-cap comparison can keep the original handler result in the protected receipt queue while the enrolled client authenticates an empty dummy response. A successful client receipt releases the genuine result once. Two local signed sessions completed in reverse order, with a wrong-attempt poll before the first delivery and duplicate polls after each delivery. The simulator's saved state received no original length at those transitions. A locally signed Qwen3 run also followed the approved client's private prompt through both dummy wire packets. The private recipient received the reference answer after a full receipt. [Approved submission and real-model replay](../proof/padded-private-submission/README.md) · [Private return](../proof/padded-private-return/README.md) · [Addressed registry and replay](../proof/padded-return-registry/README.md)

**V2 fresh attestation.** A separate shared-responder target now grants both
experiments the same restricted measured handshake. Its public forwarder
preserves the complete handshake observations and the protected successor at
every modeled cut, with one charged dispatch per action. The V2 whole-run
bound now covers application traffic interleaved with later handshakes, private
client deliveries and one shared packet-game comparison. A hidden state
difference is charged when a subsequent handshake reaches unrelated states.
Applying the bound requires a complete application driver, calibrated real
and ideal trial laws, and correspondence to the release executables. [V2 target and proof](security-experiment-v2.md#interleaved-handshake-and-application-traffic)

On completed matched streams, the approved client and issuing service now agree on both directional keys, the handler input, the authorized output and the receipt digest. The numerical variant specializes packet correctness to the four reached provider operations. A separate proof derives the approved binding from the exact returned signed fields, assuming the issuer put the requested user data in its report. [Issuer binding](../proof/v2-issued-report-binding/README.md) [Attested application and packet proof](../proof/attested-duplex-keys/README.md)

The selected ARM64 CLI authenticates before it reads a prompt and uses eight zero bytes
for every request ID. A verified adapter gives each socket its own private recipient at
opening. On matching enrollment and delivery of the two handshake messages, the ideal
registrar records that socket's authenticated session, even when clients authenticate in
reverse order. The adapter keeps a waiting input pending and ties a successful submission
to the account that accepted it. Each arm can now read its own prompt, submit and deliver before the other admits a
client. The selected reader accounts for every returned read and for the consumed prefix
before the next potentially blocking call. For a fixed sequence of private delivery rounds, the proof identifies a first difference
in the delivery seen on each poll, its recipient or its bytes. The receipt writer and private
poll can now run in the same observed round. On a covered prefix, any first difference is a
public return or, following equal public returns, a private delivery.
The original registrar can now retain its own row and check it against the authenticated
V2 socket at each receipt operation. The original client's receipt now traces to the
receive call under that grant. The active V2 order retains both handshake packets from
its socket through receipt generation. The issued game now proves which ciphertext its receipt
digests on both fixed bits. The V2 client’s raw port journal identifies the actual receive
and its reply, and a registered finish checks the original port’s digest on the received bytes.
Both journals identify when their respective session first spends its receive counter,
including when only one client has reached its receipt. Each experiment can now run its receipt
writer using its own public history and deliver an answer to an independently chosen private
recipient. For general receipt policies the finite stopped-trial proof bounds the observer’s
success gap by the mass of first public differences, first private differences and missing returns.
A two-client test completed each experiment before constructing its counterpart, in both orders.
Both selected ARM64 writers return locally after a final successful receipt send. The verified TCP
projection preserves that CPU cut without emitting a flush syscall.
On the development system the observer also checked
the client's TCP socket ownership through the response and replayed its receipt.
The deployment still needs a complete schedule and its probability law, including operations
before both endpoints authenticate. The general V2 interface also permits a caller to choose its ID
at submission. [ARM64 request handoff](../proof/model-decoder/client_transport_handoff.md) ·
[Private account and handshake comparison](security-experiment-v2.md#delivering-the-honest-return-to-the-existing-private-account) ·
[Receipt writes and private delivery](security-experiment-v2.md#observing-receipt-writes-and-private-delivery-in-one-round) ·
[Authenticated receipt routing](security-experiment-v2.md#binding-an-original-receipt-to-the-authenticated-socket) ·
[From the submitted order to the installed receipt](security-experiment-v2.md#from-the-submitted-order-to-the-installed-receipt) ·
[Issued receive rule and observed receipt](security-experiment-v2.md#the-issued-games-receive-call-and-the-registered-receipt) ·
[When each receive counter is spent](security-experiment-v2.md#when-each-experiment-spends-its-receive-counter) ·
[Independently scheduled receipt drivers](security-experiment-v2.md#scheduling-receipts-from-each-experiments-own-history) ·
[Adaptive receipt policies and stopped observations](security-experiment-v2.md#adaptive-receipt-policies-and-stopped-observations) ·
[Selected ARM64 receipt sends and local completion](security-experiment-v2.md#receipt-sends-on-the-selected-arm64-clients) ·
[Remaining V2 proof steps](security-experiment-v2.md#next-proof-steps)

The V2 honest continuation now uses the actual transport returned by the
measured handshake to authenticate its request and seal its response. For
the same optional response ciphertext and adaptive host rule, its completed
application I/O matches the service through partial writes, flushes and the
receipt. A separate CryptoVerif game now issues the offer for its own Noise
key and proves traffic secrecy, both authentication directions and receipt
origin across contexts. The Rust proof ties the wire challenge and offer
evidence to the retained channel’s two flights and directional split keys. The
finite application theorem uses the new game’s symbolic bound. Its remaining
premises include reproducing both application views and accounting for the
actual driver costs. The simulator must choose a response length when it submits the record to the packet game, before the first write. The request-header rule covers lengths that exclude a valid inference request. On an ordinary client request, a second rule can justify an empty body if an attributed cancellation reaches the public observer before submission. Both drivers can hold the real handler result privately while the policy decides. A local two-socket test reproduced the cancelled response and showed the committed driver withholding the uncancelled `hello` response when it had no public size. A public reference distribution can now drive the actual size decision. The [full V2 game bound](security-experiment-v2.md#charging-a-response-deadline-in-the-full-v2-game) now counts incorrect header predictions and correctly predicted but withheld headers at attributable first differences. Earlier stops, other public events and private differences carry their own costs. Deployment still needs the frequencies of those events under its actual schedules and evidence that its simulator can make each decision on time. [Decision at response submission](security-experiment-v2.md#choosing-the-size-at-the-response-submission) · [Handler return and observable response](security-experiment-v2.md#choosing-after-the-handler-returns-and-before-the-game-call) · [Public reference profile and checked limits](security-experiment-v2.md#what-a-public-response-size-profile-can-predict) · [Issued-key game and source evidence](security-experiment-v2.md#issued-offers-and-noise-traffic-in-one-computational-game) · [Retained-channel comparison](security-experiment-v2.md#honest-application-traffic-on-the-retained-channel)

A verified V2 dispatcher now recognizes an honest request from its issued
context, handshake and previously published ciphertext even though the
responder returns silence. CryptoVerif bounds a successful open without that
origin and a collision between first flights. The driver accounts for every
submitted port call, supplies its replica address and arguments, and preserves
the decision when later sessions start. Its call counts fit the ten resource
positions in the issued-game bound.
The dispatcher also checks the issued reply fields against the public
frame and routes setup and external-session material to a protected sink.
An unexpected reply stops the run. The external session binds its two
directional keys to the same flights and a successful second-flight flush.
For a registered external peer the driver derives the session from the
issued offer. It checks the grant against the owner, both flights and the
authenticated request, then seals that owner’s response with the released
send key. An unregistered external client can instead be served from
the public model selected by the offer and deployment policy. With the
same authenticated request and response status, this continuation produces
the permitted response bytes. A protected dispatcher now supports both
kinds of external client in one run. It proves that even when several
handshakes overlap, each continuation receives the matching earlier offer
and the two keys from its own flushed flight. [Same-run proof and local replay](security-experiment-v2.md#routing-overlapping-sessions-in-one-run)

The honest client driver now runs the offer and evidence checks before
assigning its first flight to a unique earlier issuance. Rejected offers
and failed initiator setup cannot spend that game query. Missing or ambiguous
origins among otherwise approved offers remain explicit discrepancy cases.
The handshake stream now preserves each client’s attempt across partial
reads, writes and flushes. When the admission and Noise decisions agree,
the stream reproduces the ordinary client’s calls through success or
failure. Local tests also compare the transferred bytes and error classes.
[Handshake stream and remaining conditions](security-experiment-v2.md#the-honest-clients-handshake-stream) · [Honest approval and native replay](security-experiment-v2.md#honest-client-approval-before-the-first-flight)

The ordinary client’s application call now has a checked I/O history for
every return. A successful return requires a flushed receipt for the
ciphertext that opened to the returned record. The V2 dispatcher ties this
receipt to the submitted request, the response produced for it, and the
private port installed on the same socket. For the selected Qwen3 producer
the returned record also satisfies the verified model relation for the
checkpoint named by the approved offer. Each application reader can stop after
any fragment or before a successful read returns. The service checks its
receipt against its own flushed ciphertext even if the client has already
returned. [Framed reads and service receipt](security-experiment-v2.md#partial-application-reads-and-the-service-receipt) · [Application-call and private-delivery proof](security-experiment-v2.md#from-an-approved-request-to-private-delivery)

Both V2 application dispatchers retain an external peer's one-use writer
across partial writes and release it to the selected route after its own
successful flush. The handoff preserves the keys and offer of the issuing
context. Local mixed runs finished the honest, registered and public-model
receipts and withheld the peer at every failed prefix length. Paired writes
identify which byte first differs between the two frames. A protected handoff
after flush identifies a mismatch in destination eligibility. Relating the
protected destination choice and subsequent application traffic to each
experiment's worker registration and schedule remains open.
[External socket handoff and replay](security-experiment-v2.md#external-peers-on-the-application-socket-dispatcher) · [Paired observations](security-experiment-v2.md#comparing-external-socket-observations)

The registered external path can now invoke an enrolled private handler
when its authenticated request arrives. The checked operation binds both
handshake flights, the ciphertext and the opened request to the owner's
ticket. A ticket presented to a different worker leaves that worker usable.
The received record and its receipt have a local replay through each dispatcher.
A protected roster now takes the owner at Connect, stores the measured worker
in the row for the issued context, and checks both handshake flights before
releasing that worker on its own socket. A pending enrollment can wait
through a successful flush. The deployment must still supply the protected
owner event and ticket at the corresponding cuts in each experiment.
[Protected roster selection](security-experiment-v2.md#selecting-the-worker-from-the-protected-enrollment-roster) · [Registered submission proof and replay](security-experiment-v2.md#invoking-the-registered-handler-on-the-request-that-arrived)

For an enrolled measured worker, a single issuance can now supply its offer,
the responder that finishes the handshake and the unused directional keys.
Each pending write retains the corresponding handle until the frame flushes.
Both local game adapters now complete a registered response and receipt
using that same issuer. Each returned external write now advances its
addressed socket by the reported transfer count before the next host call.
A failed write can expose the full frame and still withhold the worker. The checked installer releases
a roster-authorized worker only on the matching flushed socket. A separate
checked path certifies the owner and attempt against the dispatcher's own
roster. A one-use seat can now claim that certificate with its own flushed
socket. A premature claim preserves the certificate for retry. The live
adapter validates the actual raw game address and uses the guarded writer.
A checked mailbox now passes the actual game submissions to the measured
issuer. The registered client supplies both game key values from its own
completed Noise handshake and seals the ticket on that channel. The claimed
socket invokes the worker inside its certificate and checks the receipt for
its own response. Both local application variants exercise this path with
overlapping clients. Relating every event of that driver to the two whole-run
schedules, including stops during private work, remains open.
The registered driver now takes its pending offers, writes and certificates
from checked per-slot storage. A deferred claim restores its exact slot,
and the registered handler accepts a ticket tied to the same roster loan.
The reply constructor and initiator acceptance rule cover the game return
and both successful Noise flights under explicit primitive correctness laws.
The live callback now derives its protected reply from the history of honest
first flights already returned by its game port. It can release external keys
on a miss only with the matching registered initiator. For that registered
route, a successful physical flush produces the one-use acknowledgment needed
to claim the worker. The proof still needs a causal account of who has the
first and second flights at each observation.
A registered peer can now take its second frame from the writer's recorded
physical prefix and complete on its own read. Every proper prefix withholds
completion. All bytes can reach the peer even if the service later reports a
flush failure. The issued game's earlier synchronous key decision still needs
an authorized causal implementation or an observational equivalence proof.
The public transcript comparison now covers adaptive scheduling of registered
second-flight writes up to the first claim that may consult a private route.
A separate enrolled path takes the original peer from delivered handshake
bytes through its own request, the matching handler, the client’s private
return and the service’s independently read receipt. Admission, private
handoffs and stops inside a pending call still need to be connected across
both complete experiments.
The separate endpoint proof now keeps the request identifier and client channel
at the peer and executes the ordinary service handler on the authenticated
request. If an accepted record differs from the corresponding honest record,
the recipient accepted another ciphertext under the reached directional key.
Accounting for those decisions on an arbitrary scheduled external session
remains open.
[Separate client and service custody](security-experiment-v2.md#separate-client-and-service-custody-on-the-application-stream) ·
[First use and the registered exchange](security-experiment-v2.md#first-use-of-a-registered-responder-and-its-delivered-request) ·
[Registered peer delivery and synchronous keys](security-experiment-v2.md#what-the-registered-peer-knows-when-the-writer-returns) ·
[First-flight classification and the registered socket flush](security-experiment-v2.md#first-flight-classification-and-the-registered-socket-flush) ·
[Per-slot storage and ticket origin](security-experiment-v2.md#preserving-other-sessions-and-identifying-the-registered-client) ·
[Registered issuer through service receipt](security-experiment-v2.md#from-the-registered-issuer-callback-to-the-service-receipt) ·
[Admitted calls and certified sockets](security-experiment-v2.md#checking-the-admitted-call-and-the-registered-socket) ·
[Returned socket writes and worker installation](security-experiment-v2.md#recording-each-returned-write-on-the-registered-socket) ·
[Game-port replay](security-experiment-v2.md#testing-the-same-issuer-at-the-applications-game-ports) · [Single-issuer proof and replay](security-experiment-v2.md#one-measured-issuance-for-an-enrolled-worker)

A separate V2 dispatcher can choose request and response sizes before the
session starts. The proof gives the first differing response-header byte
when a choice misses and identifies when complete packet frames match under
paired Noise seals. Two completed selected-model calls can return the same
private record even after their public frames differ. The deployment-wide
probability of a visible size error remains open. [Public size strategy and private returns](security-experiment-v2.md#choosing-honest-packet-sizes-before-the-session-starts)

For either reference ARM64 service, a completed copy of the response plaintext covers its exact byte extent, including overlapping stores. If the fixed leakage policy delivers this copy’s exact service-side store footprint and identifies its completed return in time, it determines the ciphertext length before any subsequent response-header write. The argument requires attribution to the same worker and invocation. A stop during the copy can leave an incomplete footprint, and a stop afterward can prevent the write. How often a deployment publishes that information remains open. [Response seal footprint and evidence](../proof/response-seal-footprint/README.md)

For two completed calls, the selected producer's actual cancellation polls
now determine private-return agreement under a shared rule for those polls.
The running service's socket events must still justify that rule or contribute
a discrepancy to the bound. [Cancellation and paired private returns](security-experiment-v2.md#from-cancellation-polls-to-the-two-private-returns)

The full proof still needs the correspondence of ideal operations,
cancellations and honest private deliveries to the
running application at each schedule cut. [Registered peer](security-experiment-v2.md#a-registered-external-peer-on-an-issued-session) · [Public-model peer and local replay](security-experiment-v2.md#an-unregistered-peer-using-the-public-model)

The revised ARM64 development client used in the local hardware test now has
its own native checks for P-384 method dispatch, scalar range checking, the
callback schedule and both successful modular products. The receipt binds
these checks to the tested client. Its native callback imports all 48 digest
bytes with the selected 384-bit group order. The signature adapter imports
the two 48-byte components in wire order. Numerical inversion and point
arithmetic remain dependencies of the full verdict. [Revised scalar proof](../proof/v2-arm64/README.md#native-signature-checks-on-the-revised-client) · [Native input proof](../proof/v2-arm64/README.md#native-digest-and-signature-imports)

The revised client and packaged verifier also enforce the hardware's
nine-field outer map framing in their native document decoders. Each checks
the final break byte, exact consumed extent and required field IDs before
passing the document descriptor to claims extraction. This result uses the
entry reader's contract. [Native document framing](../proof/v2-arm64/README.md#native-framing-of-signed-nitro-documents)

The revised client constructs its COSE signature input from the original
payload bytes, including the hardware map's closing byte. Its native call
path carries the resulting buffer to SHA-384 and all 48 returned digest
octets to the P-384 adapter. The source replay connects this message to the
accepted-offer theorem. [Signed-message proof and dependencies](../proof/v2-arm64/README.md#original-payload-bytes-at-the-signature-check)

**Fresh attestation remains an open V1 limitation.** The real/ideal target asks the simulator to supply every signed offer under the pinned root. A public client can test approval before submitting a private request. If the simulator chooses its archive from prior observations and the next challenge is conditionally uniform, ideal approval is bounded by the expected number of archived epochs divided by `2^256`, plus the probability of a provisioning, leaf-coverage or cryptographic exception. A candidate restricted interface now runs the service’s challenge, offer and handshake reply on one protected epoch. Establishing a production provider with the required issuance, timing, failure and scheduling behavior remains open. [Public acceptance test and setup choices](../proof/ideal-attestation/README.md) · [Measured handshake candidate](../proof/ideal-attestation/MEASURED-PRELUDE.md) · [Plan for resolving fresh attestation](../NITRO-HANDOFF.md#plan-for-resolving-the-limitation)

For a bounded sequence of issuer interactions, the exact distinguishing advantage on the normalized public issuer log splits into two contributions at each reached history. The first comes from stopping or selecting the next claim. The second comes from the issuer’s reply. The two sides may follow different schedules and retain different hidden issuer states. Converting this result to a deployment bound requires calibrated distributions over complete interactions. [Issuer feedback and adaptive scheduling](../proof/application-issuance-coupling/README.md)

A public reference issuer can select its next normalized reply from an integer-weight table keyed by the reached claim history and current claim. It uses a fresh byte for each reached query. The computed likelihoods and certified source counts bound differences over complete issuer histories. The table can return exact stored document bytes. If it is fixed before a conditionally uniform challenge, D distinct table challenges let it give a non-missing reply with probability at most D/2^256. Issuing a fresh valid signature and establishing the production history distribution remain separate obligations. [Causal public issuer sampler](../proof/causal-issuer-sampler/README.md)

A finite composition now accounts for the retained responder when the measured handshake continues into application traffic. The advantage is bounded by the first protected-state or public-observation mismatch in the prelude, the two arms’ complete public-view discrepancies, and the shared-bit Noise game bound once. Applying it to a deployment requires the device transition laws, an efficient driver for both game arms and a leakage-respecting continuation with the correct joint public law. [Protected continuation and global bound](../proof/ideal-attestation/CONTINUATION.md)

The finite application experiment now includes each honest client's addressed private replies. An adaptive environment can submit its next request after observing a result. Its distinguishing advantage is bounded by the probability of the first public difference plus the probability of a private delivery difference while the public views still agree. Applying that bound requires a coupling with the actual deployment marginals and a bound for each kind of difference. [Adaptive environment and private delivery](../proof/ideal-attestation/JOINT-ENVIRONMENT.md)

The joint environment also has a computational composition theorem. The same adaptive reduction runs on both challenge-bit arms. Its guessing advantage is charged once, between the source-to-game and ideal-to-game discrepancies. Each of those discrepancies includes private delivery. The abstract oracle trace has one query per executed round; a concrete packet implementation must account for the operations represented by each query. [Shared-bit driver and bound](../proof/ideal-attestation/JOINT-GAME.md)

For trials driven by finite fresh fair-bit tapes, the two required couplings can now be constructed. Conditional on each weighted initial setup, a bit can be flipped using only earlier bits. The full tape remains uniformly distributed. The source, ideal service and common game can interpret each available prefix differently. The checker derives all four complete trial distributions and retains the mass of prefixes where the environment stops early. A deployment still has to identify its entropy, event schedule and interface with the sampling programs. [Causal sampling and the application bound](../proof/ideal-attestation/causal_trial_sampling.md)

The sampled application bound can now consume local probability budgets at each reachable history. A still-running prefix with equal observations can incur its first public or private discrepancy on the next block of fresh randomness. Stopped prefixes and earlier discrepancies keep their existing mass. Summing the conditional budgets yields the two whole-run costs while retaining a single shared-bit game term. Concrete values for those budgets still require the deployed execution laws. [Conditional first discrepancies](../proof/ideal-attestation/causal_round_loss.md)

The same reduction now runs the repository's executable packet scheduler. From an empty queue, a refused command leaves the underlying oracle unchanged, and a submitted command counts even when its response is silent. The proof derives the actual per-channel and per-lane caps and the total of at most `1 + 4A + 5E` submitted calls for `E` contexts and `A` available attempts. The concrete oracle implementation, feedback policy and joint randomness still need to match the computational experiment. [Adaptive packet calls and resource bounds](../proof/ideal-attestation/packet_environment.md)

For a reached application round, the checked public header offer now supplies a local term in this bound. With the conditional profile calibrated on the selected next random blocks, its byte mismatch mass is the eligible mass minus the score of the committed offer. Other public differences, including feedback, retain their own charge. Private differences count only while the public observations agree. The deployment must establish which transfers satisfy the addressed writer conditions and the actual conditional weights. [Public header contribution to the application bound](../proof/ideal-attestation/header_round_loss.md)

The responder can choose one header for every execution with the same public history, current signal and command. For this choice, the proof needs the total weight of each accepted byte string across those executions. Their hidden histories can have different individual distributions. A deployment must still justify those aggregate weights and account for feedback, private replies and any uncovered public histories. [Calibration from public information](../proof/ideal-attestation/header_public_groups.md)

When the eligible total is known and only some public byte counts are certified, their overlap with the reference bounds the probability error for every event on those bytes. On the two equally weighted archived schedules, accounting for one held-out schedule gives an error bound of one half. Accounting for both gives zero. A deployment must establish its own eligible total and covered counts for each public context. [Partial public counts and exact finite bound](../proof/ideal-attestation/header_overlap.md)

Imperfect calibration can now be carried through an application round. For each covered public history, the proof converts the reference prediction score and its error allowance into an upper count of missed transfers. It also charges other public differences, preserves private deliveries and accounts for uncovered histories. Operators may supply lower public counts and an eligible total without enumerating the complete actual histogram. [Robust calibration in a reached round](../proof/ideal-attestation/header_robust_calibration.md)

The stopped V2 issued-game bound now derives its four full-trial distributions for bounded samplers under a common weighted setup and fresh fair bits. Both fixed game devices preserve the original round inputs. A release claim still needs a single permitted simulator for each adversary across admitted environments, a correspondence between the samplers and actual executions, and bounds for observable discrepancies and cryptographic operations. [Sampled issued application bound](../proof/shared-responder-v2/issued_trial_sampling.rs)

One finite application theorem now combines the header and callback results. On each arm it uses the same executions to bound the public header differences and count the private delivery differences that occur while public observations still agree. It sums both arm bounds with one cryptographic guessing term. Applying this theorem to a deployed service requires the source and ideal execution laws, the corresponding public counts and callback receipts, and a bound for the actual cryptographic game. Fresh attestation and enclave lifetime also remain deployment obligations. [Two-arm application theorem](../proof/ideal-attestation/joint_header_callback_bound.md)

The protected device prefix and the private application observer now share one finite experiment. Its two arms can take different device paths. A first mismatch in public output or retained state incurs at most the remaining ticket mass. Matching, accepted handoffs retain their actual joint distribution of public history and protected state. This gives a bound for a test that examines both the attestation history and the client's private replies. [Measured prefix and application theorem](../proof/ideal-attestation/measured_application.md)

The packet reduction runs the same adaptive observer against both challenger arms. It uses the public command and private feedback to drive the packet machine and counts the calls actually forwarded. Its arithmetic theorem uses the exact CryptoVerif resource order and covers the complemented observer as well. The computational interpretation still needs a feasible implementation with the specified challenger law. [Packet reduction](../proof/ideal-attestation/middle_packet_reduction.md)

There is now a single theorem from the measured device prefix through the packet game to the client's private replies. It groups successful matched handoffs by the entire public history and preserves the conditional distribution of hidden keys within each group. It adds each group's packet bound in the units of the full experiment. A deployment must justify the packet security premise after selection on both protected-state equality and the public history. [Conditioned application theorem](../proof/ideal-attestation/conditioned_packet_application.md)

An alternative theorem uses one packet program over all deployed prefixes. It avoids a cryptographic assumption for every selected group and pays at most one additional prefix mismatch mass. This route requires a feasible program for the joint public history and protected challenger state on the original packet interface, including the bootstrap's calls and resources. [Application theorem with a single full-prefix game](../proof/ideal-attestation/unconditioned_packet_application.md)

In the packet process, successful context registration now has a unique prior responder-key announcement. CryptoVerif connects that key and the registered prologue, challenge and offer to the Noise roles and the client receipt. The application must still bind those public inputs to genuine measured issuance and justify the native key representation. [Public responder-key origin](../proof/noise-packets/packet_context_origin.md)

The packet-game term can be calculated from the signed expression produced by the pinned CryptoVerif proof. Verus checks the expression for arbitrary resource counts and primitive assignments and converts both guessing orientations to the application's integer denominator. A deployment must establish that the driver fits those resource bounds and justify its primitive estimates over the full resource domain. [Exact packet advantage and assumptions](../proof/noise-packets/packet_advantage_bound.md)

A checked bootstrap constructs the source offer and binding from the exact 32-byte public key returned by the packet context. A permit binds issuance to that challenge, key and deployment. The bootstrap checks the two public frames before recording readiness and can set up additional contexts on the same started challenger. Its release use requires a legitimate restricted issuer and agreement between the packet output representation and the measured service. [Public bootstrap](../proof/ideal-attestation/public_context_bootstrap.md)

The trusted client can now be checked against the bootstrap even when it receives different offer bytes. Approval either agrees with the issued tuple or identifies a same-challenge prior owner, a concrete provisioning or key-reuse incident, an unrecorded signed claim, or a hash collision. A fresh client challenge rules out the prior-owner case when the issuance record is complete. A deployment must establish that record and the real verifier and issuer laws. [Which offer the client approved](../proof/ideal-attestation/issuer_offer_origin.md)

The executable packet suffix now accepts the scheduler, queue and sealed port returned by setup. Its next legal role operation uses the existing context, and a previously consumed slot stays consumed. This gives the joint application proof a sampler for the state actually reached. [Retained scheduler and challenger](../proof/ideal-attestation/retained_packet_driver.md)

A linked, uniform 32-byte draw by the trusted client can hit any one challenge already on the issuance ledger with probability 2⁻²⁵⁶. The proof charges the distinct exposed challenges before each draw and accounts separately for caller-chosen challenges, later registrations and incomplete sampling linkage. [Challenge exposure in the trusted-client approval bound](../proof/ideal-attestation/client_challenge_exposure.md)

The public packet adapter supplies a lossless representation for the actual pair of Ready frames. A successful sequential setup identifies their challenge and offer with the values submitted at that context. The measured implementation still needs to realize the abstract challenger's public atoms and the scoped issuance capability. [Typed setup replies and observer theorem](../proof/ideal-attestation/typed_setup_reply.md)

The complete sequential theorem also accepts bounds on the discrepancy between the acquired and measured setup on each arm. Local couplings must preserve each arm's conditional transition distribution at the reached public history. The theorem charges a first public difference or a residual difference on surviving handoffs and carries the two arm costs into the final application bound. [Constructive setup-population transfer](../proof/ideal-attestation/setup_population.md)

The finite application replay derives both measured endpoint laws from one supplied joint transition table, checks their setup certificates and evaluates the complete ticket bound. The public-history overlap theorem limits the open and closed masses that can be shared across those laws. A deployment claim needs evidence tying its transition counts, hidden states and continuation costs to the selected release. [Replay a complete finite case](../proof/ideal-attestation/measured_application_replay.md) The represented-setup specialization proves the same application bound for finite tables with the correct weight of each complete signature. [Measured and acquired table correspondence](../proof/ideal-attestation/represented_setup.md) The recorded acquisition returns both the retained session and the public account of that same execution, including silent replies and rejected attempts. [Recorded acquisition export](../proof/ideal-attestation/recorded_setup_export.md) The policy-mixture theorem combines conditional application bounds for a common prior over setup policies, including when their finite ticket totals differ. [Seeded experiments and observer](../proof/ideal-attestation/policy_mixture.md)

The stopping observer’s runtime calculation charges each reached prefix scan, including the initial empty scan, before checking the signed packet time budget. A deployment must supply operation prices and bound the rest of the adversary and environment in the same units. [Public observer costs and runtime](../proof/ideal-attestation/stop_observer_cost.md)

The [one-pass observer](../proof/ideal-attestation/incremental_stop.md) preserves the same public stopping decision and inspects each observed token once. Its [whole-run budget](../proof/ideal-attestation/incremental_observer_budget.md) prices repeated invocations against the full sequential game, including calls that stop on the empty prefix.

The lower-count replay checks optional weighted populations and distinguishes a terminal stop from an unfinished archive. Its fixed-input native monitor example leaves one of three tickets uncovered. [Archived inputs and numerical replay](../proof/ideal-attestation/censored_native_replay.md)

A verified observer can stop after any recorded public I/O event, including after a partial frame write. The honest QEMU relay archive exposes 156 returned reads and writes on each of the two CPU configurations. Lifting the result to a live relay requires its executions to realize the same prefixes. [Public stopping rules](../proof/ideal-attestation/stopped_public_observer.md)

The application bound now accepts lower counts for disjoint terminal observations when some executions stop partway through setup or a suffix. A prefix from a running execution earns zero agreement credit. A genuine stop can earn credit when both arms share its entire observed record and a common observer. [Terminal and unfinished records](../proof/ideal-attestation/censored_application.md)

For an ordered offer transfer, the verified cursor history identifies the exact prefix available at each sender, relay and client cut. The historical paired run exercises the document boundary on both selected service images. [Partial offer observations](../proof/offer-wire/offer_prefix_observation.md)

For the recorded per-attempt format and the historical stop summary, the same retained session produces the same suffix transcript, packet calls and verdict under the corresponding observer. Comparing separately acquired populations still requires their weighted endpoint correspondence. [Concrete observer correspondence](../proof/ideal-attestation/attempt_observer_bridge.md)

An executable format now publishes the ordered public attempts used by the application decoder. The paired finite fixture compares both formats with the same inputs, preserving the separately recorded requests, outcomes, stop reason and gate. [Per-attempt acquisition and replay](../proof/ideal-attestation/measured_application_replay.md#replay-one-event-per-completed-attempt)

Closed runs with the same complete public history produce the same observer verdict, even if their protected state diverged. The checked application theorem uses the minimum weight shared at each closed history and charges the remaining mass in full. [Application bound from closed public histories](../proof/ideal-attestation/measured_application_replay.md#bound-the-application-from-closed-public-histories)

The application theorem now derives the acquired protected endpoint from the public record and the private initial seed on each weighted run. This removes a separate final-state calibration input on the acquisition side. [Reconstruction and remaining evidence](../proof/ideal-attestation/initial_seed_application.md)

A bound for complete per-attempt observations transfers to a coarser public presentation on the same executed policy and suffix when the checked projection conditions hold. In a finite example, two terminal failures share their summary label but remain distinguishable from their recorded attempts. [Projection theorem and converse example](../proof/ideal-attestation/public_observer_projection.md)

The sequential theorem can use [horizon-specific resource bounds](../proof/ideal-attestation/sequential_query_budget.md). Its seven signed traffic counts are limited by the number of suffix rounds that can run. The full program also pays for setup, refusals and silent outputs as specified by the driver. [Probability and runtime calculators](../proof/noise-packets/sequential_packet_calculator.md)

The [sequential application theorem](../proof/ideal-attestation/sequential_packet_application.md) extends the complete bound to a public policy that chooses each next context after seeing earlier outcomes. It counts the full sequence and resumes the actual scheduler for the private suffix. Applying it to a release requires the two joint endpoint laws on the entire public history, scheduler state and remaining challenger randomness, together with the signed packet and within-arm bounds.

A bounded public policy can open further contexts on the same scheduler. Each attempt records its requests and replies. A terminal attempt ends the sequence, and earlier ready contexts retain their scheduler eligibility. [Bounded public context setup](../proof/ideal-attestation/multi_context_setup.md)

The complete application bound now includes the executable initial context setup followed by traffic on the same live scheduler and sealed port. Either arm can reach its own distribution of scheduler state and challenger randomness. Its application to a release requires each of those full joint laws to agree with the measured experiment, the issuer and port to be computationally realizable, and both within-arm costs to be justified. [Application theorem for a reached packet context](../proof/ideal-attestation/reached_packet_application.md)

There is a quantitative limit on joining the two services by independently drawing their keys. For the selected original native responder, one fresh uniform clamped draw matches a fixed byte target with probability at most 2⁻²⁵⁰. Even with a public decision to stop early or withhold an output, at most q draws give an upper bound of q × 2⁻²⁵⁰, capped at one. A practical bootstrap therefore needs an explanation of how the issuer and packet challenger share one legitimate context. [Independent key bound](../proof/ideal-attestation/independent_offer_key.md)

The packet reduction's 35 runtime aliases can now be bounded from uniform operation-cost intervals and the covered query caps. The proof checks the signed coefficients against the selected game, including the negative offsets and both branches of maximum operations. The concrete adversary and primitive operation costs remain deployment inputs. [Signed runtime envelope](../proof/noise-packets/packet_runtime_envelope.md)

With all 32-byte strings as the hash-output carrier, the inverse-cardinality term contributes exactly twice the initiator configuration count divided by 2²⁵⁶. Its calculator template also includes the two clamped exponent collision terms and leaves five primitive families open. [Hash-output carrier and exact coefficient](../proof/noise-packets/packet_hash_carrier.md)

Two primitive entries in the packet expression can now be evaluated for the selected game sampler. Hitting a fixed exponent and equating two independent exponent draws each have probability 2⁻²⁵¹. Applying these fractions to an actual release requires the conditional entropy law for every relevant draw. [Clamped exponent distribution](../proof/noise-packets/packet_exponent_law.md)

## Software evidence for the pinned artifacts

**Selected artifacts.** Both complete ARM64 service executables now rebuild byte for byte from their recorded Git revisions, candidate patch and toolchain. The later clean software-gate source, built with the recorded static-SHA patch and explicit link layout, also reproduces every loaded byte of the framed image and its entire stripped executable. Both profiles use the same pinned client. A signed release can be checked against the complete executable and model hashes, the embedded EIF payloads and independently recalculated PCR0–PCR2. The recorded qualification runs used developer keys. Selecting a production target requires an independently trusted operator key and a signed release for that target. [Exact service rebuilds](../experiments/static-sha256/README.md) · [Client build](../experiments/arm64-client/README.md) · [Signed release verification](../tee/RELEASE.md#match-the-signed-release-to-the-arm64-application-proofs) · [Release evidence and operator inputs](RELEASE-EVIDENCE.md)

Release selection now checks the artifact identities, shared proof dependencies, and the calibration and held-out roles for the conditional header and callback results. It compares five ordinary callback source files with the signed build inventory. The staged exhaustion gate and the distribution of scheduler outcomes still require deployment evidence. [Conditional proof evidence in the release selector](../tee/RELEASE.md#match-the-signed-release-to-the-arm64-application-proofs)

Both candidate service images now have a checked path from the constructor's qualified entry to an eventual return to its caller. A HOL Light transfer proof checks the framed image against every fixed memory observation in the original constructor entry predicate. It carries the original postcondition when six specified input regions avoid the image replacements. Applying the result to a running service still requires the constructor's original entry conditions and the actual inputs at that call. [Service constructor return across profiles](../proof/service-handshake-profile-transfer/README.md)

The actual caller in both service images supplies the constructor's private scalar, binding and receiver from two active stack frames. Given stack and ELF mapping ownership, HOL Light derives all thirty separation checks and carries the six-instruction call sequence to the constructor return. The original object and input-memory conditions still apply. [Reached responder constructor](../proof/responder-caller-separation/README.md)

**Attestation and handshake.** On both services the 32-byte request binding reaches the real NSM ioctl. For the canonical success response, the returned document has exactly the supplied contents. All nonempty document lengths through 12,262 bytes reach the selected client's verifier unchanged under ordered, faithful delivery, including partial writes and reads. The client checks its trust and policy gates. Its native second-flight reader accepts exactly the calculated RFC 8439 tag and installs the ordered transport keys on success under the stated machine preconditions. The device's fresh signature for this challenge and responder, the trusted clock and policy distribution require deployment evidence. [Device interface](../proof/nsm-issuer/README.md) · [Document to client](../proof/offer-wire/README.md) · [Client approval](../proof/client-approval/README.md) · [Native second flight](../proof/model-decoder/CLIENT-OPEN.md)

The release qualification tool can retain a complete AWS-signed offer from a separate, freshly challenged enclave connection. A reviewer can recheck the offer against the signed release and its measured EIF payloads at the observer’s recorded time, using an archive digest obtained independently. The pinned client’s live application check and the offer capture consume different one-request launches. A fresh operator-approved collection and the platform issuance law remain open. [Public offer capture and replay](../tee/RELEASE.md#archive-a-separately-issued-public-nitro-offer)

The signing-time ownership theorem now locates a monitored client’s checks in the authority history by their order. It preserves intervening signing reports, handles repeated equal requests, and derives its ownership or exception result on the authority’s original decision-time record. A deployment must authenticate that record. [Monitored approval and issuer history](../proof/monitored-session-owner/README.md)

When both endpoints complete and the byte segments match in both directions, the client’s authorized output is exactly the completed prefix from the service handler invoked on its request. The source proof recovers all seven frames from the two streams and uses directional Noise agreement at the reached records. Post-approval ARM64 fixture replays cover both service profiles. [Completed client and service exchange](../proof/duplex-application-response/README.md)

The instrumented client retains its exact approval, verification second and signature replies through the request and local receipt flush on that Noise session. On returning failures the proof also limits which partial writes can have reached the stream. [Monitored client session](../proof/monitored-client-session/README.md)

The joined success theorem starts from the capabilities returned by the monitored client call and the completing service call. It binds the bytes authorized for stdout and the receipt to that handler and relates the approved transport to the issuer history captured at the actual approval decision. With faithful authority records, that transport has a unique owning epoch or one of the stated signing, provisioning or hash exceptions. [Conditional end-to-end session theorem](../proof/owned-duplex-session/README.md)

For endpoints linked to the same two-flight Noise handshake, an arithmetic ChaCha20-Poly1305 proof derives the two record-opening implications from the directional keys and each provider’s interpretation. Sending the request preserves the client’s ability to open the first response. Native replays pass each selected binary’s actual seal output into the peer’s open routine. [Paired traffic keys and the completed exchange](../proof/duplex-traffic-keys/README.md)

For the monitored client and completed service, the first request and response ciphertexts now equal the numerical Noise seals of the records used by the two endpoints. Opening each ciphertext recovers that record. The result follows from the paired handshake key slots and each provider’s arithmetic contract, carries the same handler call and receipt, and retains the issuer’s signing-time ownership alternatives. [Owned Noise exchange](../proof/owned-noise-exchange/README.md)

For arbitrarily interleaved connection histories, each byte read on a FIFO stream has a unique earlier write at the same connection, direction and offset. Starting from a drained connection, each peer’s consumed segment is a prefix of the other peer’s writes even if forwarding stops with bytes pending. Four local socket relay instances exercise the production forwarding body. Applying the theorem to a deployed client and service requires identifying their socket and qualifying its FIFO behavior. [Relay histories](../proof/multiplexed-session-relay/README.md)

A local Linux client using the development authority returned the actual Qwen answer before the proxy forwarded any receipt bytes. The service then read 0, 17 or all 36 bytes. It observed EOF in the first two runs and completed in the third. A fixed callback separately exercised every cut from 0 to 36. [Model and receipt observations](../proof/receipt-interruption-replay/README.md)

The service now carries a proof witness once it attempts its third emission, even if it returns an I/O error during the response write or while reading its receipt. The witness retains the handler’s actual request and completion, the ciphertext, the prefix written and the exact receipt bytes consumed. Only the confirmed phase records an accepted receipt. [Returning service proof](../proof/interrupted-service-response/README.md)

When a client releases output and the service reached response sealing, the endpoint streams need agree only on the bytes actually read. With the paired Noise slots and reached primitive contracts, the client’s output equals the completed prefix from the actual handler. The service can return before receiving any of the receipt. [Authenticated output on an interrupted exchange](../proof/interrupted-client-exchange/README.md)

Given a released answer, any ordinary service return and their observations on the same FIFO connection, the service necessarily reached the response emission. The final encrypted response byte has a unique earlier write inside the selected call interval. Even byte-identical releases on separate sockets or ordered intervals have distinct occurrences. With the paired Noise and provider conditions, the proof identifies the actual handler output and classifies the service return by the receipt bytes consumed and digest agreement. [Released handler output on an interrupted connection](../proof/relayed-handler-output/README.md)

CryptoVerif prints separate upper bounds for a failed initiator-receive correspondence and a failed responder-receive correspondence. The calculator evaluates each original expression at the specified scheduler limits and converts it into a maximum integer failure mass on the full packet-game law. Each use requires justified primitive bounds for that expression’s calls. [Authentication costs by direction](../proof/packet-authentication-cost/README.md)

For a numerical first-record opening, an ordered per-key replay either identifies a prior encryption that returned that ciphertext or derives a fresh accepted ciphertext at the reached operation. The replay recomputes replies, retains rejected opens and tests prior key exposure and nonce reuse. A prior return can belong to another session or direction. [Causal first-record accounting](../proof/causal-record-authentication/README.md)

On active delivery, the released answer still comes from the matched handler on the original body whenever the two reached record ciphertexts agree. Otherwise the proof identifies the specific numerical opening of a different client response or service request. This also covers a nominated service that returned before emitting a response. [Active delivery on the actual endpoints](../proof/active-record-exchange/README.md)

The whole-run receive correspondence compares occurrence counts for the same thirteen event fields. A matching send elsewhere in the run can be later than the receive. The scheduler proof obtains an earlier source from the corresponding prefix and distinguishes another context with the same static key and prologue. [Packet receive events and their origins](../proof/packet-authentication-origin/README.md)

For active record delivery, the weighted application theorem prices both receive correspondences for the full packet-game law. It bounds the mass of selected trials in which any released answer lacks attribution to its nominated service. It separately counts unresolved source evidence, disagreement between the two recorded histories, and matching sends from other operations. A deployment value requires a faithful law comparison, coverage of all selected releases and justified primitive costs. [Active application authentication bound](../proof/application-authentication-bound/README.md)

The monitored client and service contribute their actual first noise records to the ordered key history. On a released answer, the two earlier peer operations can explain the exact handler output. An unmatched reception identifies a prior different operation or a fresh accepted opening, with exposure and earlier nonce reuse recorded at that cut. This distinction uses the order and coverage of all calls under the reached key. [Endpoint record integrity](../proof/source-record-integrity/README.md)

Seven archived native schedules for the two ARM64 service profiles yield 56 record calls when replayed on the addressed Snow scheduler. The full event fields agree for 24 successful openings. For each one, the relay collected the sender’s whole frame before forwarding it to the receiving endpoint. Four rejected opens consume calls and produce no receive event. Two completed model records match their own sending and receiving operations. [Native packet events](../proof/native-packet-events/README.md)

The selected ARM64 client reaches its first response open only after the request seal has returned. A failed first socket write can still follow a successful seal. Stopped response headers and bodies can return before any open. Eighteen recorded executions distinguish these paths from a rejected tag or an authenticated record that fails application validation. [Native client record sites](../proof/native-client-record-sites/README.md)

The addressed scheduler counts all seven packet input ports, including activations that return silently. A checked scheduler with per-port quotas can stop before a call that would exceed its limit. These limits bound both original directional authentication expressions for that governed experiment. Applying them to an existing native deployment requires evidence that its execution obeys the same bounds. [Scheduler resource proof](../proof/packet-schedule-resources/README.md)

The returning service retains its successful request opening even if record validation fails or the response is never sealed. It identifies the actual plaintext prefix and ciphertext from the third input frame, and distinguishes a successful open from a handler invocation. [Service request opening before response sealing](../proof/service-request-open-prefix/README.md)

The application authentication bound also admits separate weighted source and packet-game populations. It charges uncovered selected source mass, including censored releases, and limits how much source mass can use each game outcome. The two directional costs apply to the full game population. [Authentication with partial execution coverage](../proof/application-authentication-coverage/README.md)

For every finite prefix of the selected client's six-function control-flow graph, each seal, open, encrypt and decrypt issue is accounted for as either returned or outstanding. The Verus theorem allows arbitrary interleavings among the represented first-request invocations. Applying it to native sessions requires faithful assignment of steps to invocations and the selected helper call discipline. [Native client provider prefixes](../proof/client-provider-prefixes/README.md)

On two QEMU CPU profiles the selected client resumes successfully from eleven recorded native program counters and from partial response frames of 0, 2, 4, 11 and 35 bytes with the peer still connected. Each resumed execution yields the same status and receipt as the uninterrupted public fixture. [Held native client executions](../proof/paused-native-client/README.md)

For both ARM64 service images, an accepting receipt path in the decoded worker requires a typed authenticated request, a returned seal of the expected length, a response write, a receipt read and a ciphertext digest comparison. The handler can produce an authenticated error status or enter the model. Fifty-two post-handshake emulator runs distinguish these outcomes and interrupted calls. [Native service record sites](../proof/native-service-record-sites/README.md)

For fixed finite populations of application and packet-game executions, a checked certificate gives the smallest authentication-failure upper bound permitted by their association constraints. The calculator preserves the predecessor's two directional costs, handles censored source mass and allows ties after rounding. Production probabilities still require justified deployment populations and primitive bounds. [Optimal authentication coverage](../proof/optimal-authentication-coverage/README.md)

At each of the seven input ports of the sequential packet scheduler, the checked quota reaches the backend before the call can block. Every finite prefix can have one call awaiting a result and retains the actual return class of every completed call, including silent returns. The replay holds and resumes real compiled callbacks in both the original and proof-instrumented schedulers. [Outstanding packet activations](../proof/pending-packet-activations/README.md)

For the selected client, a public thread selection and thirteen instruction addresses suffice to count first-request record and cipher calls on every represented interleaving. The monitor distinguishes an early path into the error block from an actual tag rejection, and the eight pre-request observations in each native run contribute no first-request charge. It requires faithful thread attribution and observation delivery. [Public instruction monitor](../proof/client-access-monitor/README.md)

A public rule can reserve an association before the next packet reply using only an empty prefix or an already observed request ciphertext. For fixed finite populations with independently sampled continuations given those prefixes, the certified rule attains the best coverage under that reservation constraint. One synthetic example covers half the mass online although all of it can be matched after both replies. [Pre-reply authentication coverage](../proof/online-authentication-coverage/README.md)

Two simultaneously live emulated clients can have both Snow encrypt calls outstanding and, later, both decrypt calls outstanding. The public monitor follows the controller’s actual selections and individually stepped instructions. The second client completes while the first is still suspended in decrypt, and each peer validates its own receipt. [Two-client instruction observations](../proof/two-client-access-observation/README.md)

Over a supplied finite tree of public request and response observations, a policy can reserve cohorts at successive cuts to maximize final authentication coverage. The proof uses both full-game directional costs once at the terminal association. Its conditional laws, public timing and the size of the joint public tree remain explicit premises. [Authentication coverage across successive public observations](../proof/multiround-authentication-coverage/README.md)

At three observed cuts of the two-client run, native cipher issues exceed returns by two. Any pair-consistent selection of calls on one synchronous packet backend has at most one outstanding call. A reduction preserving those counts at the same cut therefore requires at least two such backends or an explicit discrepancy. Public queuing and simulation of the observed phases remain possible. [Native overlap and synchronous backend capacity](../proof/native-overlap-projection/README.md)

The packet driver can accept overlapping requests from distinct owners while one quota-governed backend executes. It buffers each genuine return until its addressed delivery. The two first-flight releases and two second-flight observations from the archived honest relay admit both tested service orders. A stateful backend can distinguish these orders, so the observed relay prefix alone cannot identify the hidden native order. The two-client [native overlap bound](../proof/native-overlap-projection/README.md) explains why an immediate mapping of all observed cipher entries to serial backend entries fails. [Public scheduling of overlapping requests](../proof/overlapping-packet-arbiter/README.md)

In six two-client ARM64 executions one client has an unfinished one-byte response read while the other completes and exits. At that point the same watched-instruction prefix and peer transfers admit an accepted response, a rejected authentication tag, or EOF before opening. The controller supplies the final byte or closes the peer after measuring the common cut. [Blocked client continuations](../proof/blocked-client-continuations/README.md)

The selected client's response-body I/O error is observable at one additional instruction location. Its verified decoder preserves the earlier marks and qualifies the error by the original thread's phase. From that block no later marked cipher call or verdict belongs to the same first request. [Body-stop observation](../proof/client-body-stop-observer/README.md)

One stateful Snow backend and the shared packet worker reproduce the blocked client’s observed bytes, charged operations and three continuations. Three independently running workers report the same cut before the checker supplies any final byte or EOF. A bad tag invokes an opening and returns silently, while EOF invokes no opening. These fixed public test inputs carry no deployment frequency. [Prospective packet replay](../proof/blocked-client-packet-replay/README.md)

The queued scheduler matches each owner's cipher issues and returns on all 46 prefixes of the measured positive two-client word, including all three simultaneous-call cuts. Serving or delivering a handle preserves its addressed operation, charge and genuine worker result. Supplying the correct operands online and establishing the native joint observation law remain separate requirements. [Queued cipher observations](../proof/queued-native-access/README.md)

A verified FIFO controller for the shared packet worker uses three counters and one worker-active bit to make its next decision. With releases closed and returning worker calls, exactly twice the number of releases minus the numbers of stored and delivered replies remain as non-waiting turns from a closed worker boundary. The two archived relay captures return replies in the opposite order to FIFO. A deployment reduction must account for that order and supply the joint law of its public inputs. [Streaming FIFO rule](../proof/streaming-fifo-scheduler/README.md)

For two public test sessions on both ARM64 CPU profiles, the queued Snow worker binds the completed response open to the same client’s later authentication branch. The correct and one-byte-corrupt tags reach the same 42 monitored schedule and instruction events. At event 43 the client accepts the correct tag and rejects the corrupt tag. EOF while the last byte is outstanding makes no open call. The general result needs an authentic first-response reference under the same traffic key, nonce and associated data, with an identical encrypted body. [Queued response authentication](../proof/queued-authentication-verdict/README.md)

A verified scheduler serves released work in FIFO order and prioritizes the lower public owner when two replies are ready. With the archived per-lane packet oracle, it reproduces the order and bytes of the two observed second flights on both CPU profiles. When one worker call is held, a completed sibling can deliver its reply immediately. The hidden native service order and its deployment probability remain open. [Ready delivery scheduler](../proof/ready-delivery-scheduler/README.md)

When the scheduler processes EOF on an incomplete first flight at the service or second flight at the client, it retains all prior game calls. On every finite continuation the stopped address issues zero new game calls. Across 104 incomplete cuts a sibling still completed its responder flight and initiator finish. A retry leaves the read pending, and a quota stop can withhold the EOF operation itself. The theorem covers the addressed scheduler and leaves physical cleanup open. [Partial session cancellation](../proof/partial-session-cancellation/README.md)

After the fixed paired client's 36-event cut, 257 fresh workers continued the two real Snow sessions from one public octet or EOF. Across the 256 complete records the client accepted one, returned its 36-byte receipt, and rejected the other 255. EOF consumed no opening. The worker generated each later watched event without receiving a native verdict. This finite fixture uses the supplied public prefix and supplies no deployment probability. [Snow final response byte](../proof/snow-last-response-byte/README.md)

The incremental two-ready scheduler now has a checked finite-prefix work bound. With R accepted releases its owner-admission loop makes R(R−1)/2 inspections on successful admissions, and F refusals add at most FR. The decision reads at most D+1 public owners across D deliveries, including a prefix cut after only one reply in a pair. Separate bounds count retained row and management-mark appends. Bounding physical copy bytes requires an allocator relocation premise; worker, packet, and public driver costs still enter the application runtime. [Ready policy cost](../proof/ready-policy-cost/README.md)

For the selected ARM64 client, EOF at any of the 52 proper offsets of the second Noise flight returns I/O error. The ordinary production caller carries that error past both the request and private-output sites. On the same addressed scheduler stream, the first-flight call remains in the ledger and this attempt makes no subsequent game call. The socket replay covers each proper offset and a complete-frame control on both emulated CPUs. This assumes an ordinary live post-approval client, faithful stream events and ordinary cleanup. The service endpoint and the deployed scheduling law remain separate. [Native second-flight cancellation](../proof/native-partial-handshake-stop/README.md)

The fixed public client's last response octet now has an exhaustive native finish table. On each of two CPU models the original Awaiting caller and Snow opener accepted 0x54 and rejected the other 255 values. The 512 socket-free runs measured the six watched instructions for each complete frame. Three prior two-client runs per CPU supply the paired prefix and EOF cut. Receipt behavior and byte totals for the other inputs use the checked application caller and ordinary read/write contracts. No production probability is assigned. [Native finite response table](../proof/native-last-response-byte/README.md)

At the fixed two-client checkpoint, one public strategy can leave the input pending, send EOF, or select any of the 256 final response bytes. All choices agree between the native projection and the Snow worker on the watched suffix and terminal receipt commitment under their stated premises. Every public rule stopping on that projection has the same accepting weight for every finite distribution of the shared seed. The common prefix is supplied and the deployment timing law remains open. [Final-byte choice and stopped observations](../proof/final-byte-choice-coupling/README.md)

Two local certificates compare the stopped public test on the active device and ideal populations to the two reference arms of the joint application theorem. Each retained branch fits both conditional next-event laws at the current public prefix. The bound adds the two prefix residuals to the original two arm costs and one middle epsilon. It requires a common fixed seed and causal strategies. The measured deployment populations and kernels remain open. [Conditional prefix coupling](../proof/application-prefix-coupling/README.md)

The two independently selected continuation words in the fixed paired-client experiment instantiate the application prefix certificate with zero residual for each shared seed, including Hold and observed EOF. A stopped test receives exactly its accepting ticket weight. Extending this result to deployment requires the actual conditional trial populations, compatible integer reservations, and the same observation interface. [Fixed-fixture prefix credit](../proof/final-byte-prefix-credit/README.md)

In six fresh paired-client runs a local peer observed 36 available receipt bytes before reading any, then 32 after receiving the four-byte header. A verified monitor acknowledged each completed socket operation. Releasing the earlier held client at the observed header or after the full receipt reversed the order of observed receipt completions. Both CPUs reproduced the public prefixes, including a half-close with no earlier-lane receipt. This local socket interface measures no native instruction chronology or deployment probability. [Paired receipt-prefix observations](../proof/paired-socket-prefix-projection/README.md)

For branching finite populations with identical next-event probabilities at the reached public prefixes, the stopped application bound now constructs integer reservations for each branch. An equal-mass root needs no scaling. A retained subtree of source mass L can refine each original ticket into L equal pieces. Unequal next-event probabilities have a separate one-step discrepancy and rounding bound. The two archived CPU profiles illustrate the calculation with assigned weights. [Branching prefix reservations](../proof/branching-prefix-reservation/README.md)

For the three real paired receipt policies, the two CPU arms have the same first 16 peer socket observations. Operation 17 identifies the policy. A stopped socket test therefore has zero advantage through the common prefix and can attain the exact total variation of declared laboratory policy weights thereafter. One illustrated pair gives 2/5. Announcing a policy before its socket action changes this experiment. Deployment weights remain open. [Exact stopped paired receipt law](../proof/paired-receipt-policy-law/README.md)

The restricted issuer and the stopped application observer now share a finite accounting theorem. Starting with the two joint populations, it charges adaptive issuer claims and responses, refunds information erased by early stopping, and measures the additional visible acquisition and suffix events. It also refunds a phase boundary when the observer cannot see it. The pre-execution bound counts residual protected configuration differences only on open handoffs. In a checked case, equal issuer logs coexist with perfectly distinguishing later replies. Deployment still requires joint source laws and a legal continuation for the selected platform. [Stopped issuer handoff](../proof/stopped-issuer-handoff/README.md)

A bounded public driver realizes the stopped test of a represented finite word population. Each reached node consumes at most one bit and scans its public row. An exact root-rank analysis covers the explicit rejection tail of a 32-bit draw. The two recorded CPU profiles replay their original six socket words under the declared laboratory weights. The conditional table and deployment sampling law require separate evidence. [Executable stopped simulator](../proof/online-application-prefix-driver/README.md)

The stopped issuer accounting now discharges both outer transfers in the joint packet application bound. Each reference attaches the already reached public setup to the original generated application trial. With active masses A and B and common packet weight W, either guessing orientation has baseline ABW out of 2ABW. The excess is B times the left issuer discrepancy, AB times the two joint arm limits and one original packet epsilon, plus A times the right issuer discrepancy. Conditional agreement on all live prefixes can give either outer comparison full credit. Applying this result to a release still requires its source populations, retained-state correspondence and two signed primitive assignments. [Issuer and packet application](../proof/issuer-packet-application-bound/README.md)

A single public table and executable stopped observer can realize the midpoint of the two packet reference laws when the table is fixed before private inputs and tests and its public next-event rates match the reference union. The verified per-arm bound charges its own issuer discrepancy, half the signed middle allowance and the finite 32-bit initialization rejection. The executable retains any earlier public prefix. An efficient public compiler and an interactive simulator for private functionality require additional evidence. [Shared stopped public driver](../proof/shared-online-application-driver/README.md)

The paired ARM64 relay supports conditional restart of the online driver at any acquired public prefix in the represented finite population. The original and framed services occupy distinct contexts and use the same client. The short and model-answer fixtures first differ on the initial byte-bearing record. Their addressed counts share 77 events before a framed-client request read of 38 or 51 bytes. The actual weighted prefix and retained observer determine the continuation on this projection. These fixture weights leave deployment frequencies open. [Conditional native handoff](../proof/native-conditioned-prefix/README.md)

The per-call packet calculator evaluates all 38 leaves of the selected signed expression at the admitted channel counts. A completed ordinary fixture with two epochs and three attempts gives the conditional subtotal 354/2²⁵¹ + 6/2²⁵⁶ for exponent collisions and the hash carrier. Five unresolved primitive families have total coefficient 114 on that vector. The calculator reports their exact joint budget for a chosen guessing target and keeps the two complete game populations and the single packet term. Deployment requires justified resource caps or complete driver laws, uniform primitive estimates and the corresponding runtime and size domain. [Per-call estimates](../proof/packet-resource-frontier/README.md)

A full-byte stopped observer now composes with the shared issuer/packet theorem using the same positive native source rows and a common public decoder. Its cost counts the first active transfer whose bytes the decoder cannot reproduce. The paired short and model-answer fixtures each use the original and framed services. Their addressed lengths share 77 events, and their bytes differ at octet four of the first full transfer. In the declared six-ticket population three tickets expose that difference. [Full-byte observer and residual](../proof/observed-full-byte-driver/README.md)

Five zero-encryption integrity terms in the signed packet game admit an adaptive full-tag bound. On the two-epoch, three-attempt resource vector their ideal-tag contribution is 24/2¹²⁸. Each also incurs the advantage of distinguishing the first 32 bytes of ChaCha20 block zero from a random function at its own query count and reduction time. The five coefficients sum to 12. Integrity terms with prior encryptions retain coefficient 18. Repeated nonces, rejection, and early stops are covered. [Blind packet integrity](../proof/packet-blind-integrity/README.md)

During the selected client's second-flight read, the stopped observer charges exactly the executions whose returned bytes already disagree with a common candidate. A pending read contributes no item. A zero return remains observable and closes the addressed read. Across the 53 unit-weight cuts on each recorded CPU, changing only the predicted last byte charges one execution. Identifying a deployment's socket-return histories and scheduling law remains open. [Stopped socket fragments](../proof/stopped-native-fragment-driver/README.md)

Two selected clients also ran concurrently over distinct loopback TCP connections with prequeued genuine Noise replies. Both reference responders and CPU models covered every proper EOF offset. In the staggered case, one reader retained a two-byte header prefix while its sibling completed a separate channel, then resumed to the correct keys and saved handshake packets. These runs observed kernel queue bytes and guest receive counts. Partial guest buffers, deployment socket assignment and a production scheduling law remain outside this measurement. [Committed TCP reader](../proof/committed-tcp-reader/README.md)

Replaying the five intermediate integrity games binds their ciphertext maxima to three public ports. In a uniformly size-bounded driver, each handshake payload is 16 bytes and each selected traffic ciphertext is a client-received response of at most 61,466 bytes. The worked resource vector gives 15,428 weighted Poly1305 blocks, 24 block-zero queries, 246,184 candidate bytes and 640 associated-data bytes. A numerical time estimate also needs bounded operation costs in the original time units. [Blind integrity reduction work](../proof/packet-blind-work/README.md)

Once addressed public wire bytes have been generated and committed, the stopped reader reconstructs read fragments without an additional byte discrepancy. The original read-only stopping rule sees the same returned fragments and EOF, including when another connection progresses or public data arrives while a read is pending. The source of the write bytes, meaningful socket return classes and the deployment scheduling law retain their own conditions. [Committed stream and passive stopping](../proof/stopped-committed-reader/README.md)

The stopped reader compares the physical return word and the application's original coded word on the same ticket. A first wrong or absent public return costs one schedule ticket. Matching labels with a missing or incorrect literal cost one payload ticket. Both arms use the same installed simulator, and the passive reader cannot stop on internal queue changes. Deployment needs a jointly realized ticket law for each arm. [Stopped-reader schedule loss](../proof/stopped-reader-schedule-loss/README.md)

For the four packet integrity leaves with one prior encryption, each accepted distinct authenticated message restricts the Poly1305 multiplier to at most eight polynomial root sets. In the worked resource vector the weighted ideal contribution is 156,336 / 2¹⁰⁶ for programs satisfying all source byte caps across the hybrids, or 4,123,168,603,792 / 2¹⁰⁶ using the provider ceiling on supported encryption inputs. Four joint ChaCha20 block-function distinguishing advantages remain at weights 4, 4, 4 and 6. [One-encryption packet integrity](../proof/packet-exposed-integrity/README.md)

A single executable public gate enforces the plaintext and ciphertext byte ceilings for both traffic directions and the two handshake payloads. Its decision uses channel readiness and the chosen buffer length. The checked original and dummy senders have equal lengths in both arms. For an arbitrary policy the original packet distinguishing gap is bounded by the guarded gap plus the probability of reaching the first eligible out-of-range input in each arm. These probabilities are zero on runs whose forwarded inputs project from the verified source histories. [Public packet size guard](../proof/packet-uniform-size-guard/README.md)

The bounded FIFO consumer feeds actual read fragments into the original public stopping rule. On the same qualified source tickets it preserves the existing schedule and payload discrepancy counts. Through the reached cutoff its commit and return copy loops cost at most twice delivered bytes plus the registered workspace. Observer history, ciphertext generation, capacity failure mass and deployment timing retain separate conditions. [Stopped bounded reader composition](../proof/stopped-ring-schedule/README.md)

An installed source Noise simulator generates the framed second handshake flight from locally fixed key material, its binding and the reached first flight. Common driver decisions commit addressed groups to the actual bounded FIFO; a positive return publishes only its generated slice. Both archived identities reproduce their native packets. Changing the local ephemeral incurs a payload discrepancy at a reached unequal byte under a matching schedule. Deployment key/session coupling, conditional traffic laws and total simulator cost remain open. [Generated responder commitment](../proof/generated-responder-commit/README.md)

For the declared packet workload, the four encryption-exposed integrity testers use at most 259, 963, 2 and 4 full ChaCha blocks under the public byte guard. The original signed coefficients give weighted upper counts of 39,048 Poly1305 blocks and 311,404 XOR bytes. The checked tester prices an exact replay and a novel authentication as alternative operations and stops on the first newly accepted candidate. Each leaf retains its own signed time argument. Deployment timing rates and the four full-block advantages still need evidence. [Stopped tester cost](../proof/packet-exposed-tester-work/README.md)

One installed ticket now initializes the actual Noise writer and the existing byte-bearing observer with the same driver and rank. For every positive 32-bit table mass the 128-bit initializer admits every draw. The single rank-bias bound applies to a joint test of that representative. Noise authentication, the public cutoff, blocked writes and the need for a common deployment law retain their original conditions. [Total responder enrollment](../proof/total-responder-enrollment/README.md)

The primitive-certificate checker checks each of the nine ChaCha upper estimates against the correct signed time plus its wrapper cost and the individual query ceiling. It substitutes the result at the original leaf and preserves the other signed calls. When estimates are missing, it reports the exact target budget and their remaining weights. The unguarded caller needs a first-refusal bound in each arm. Actual time, cryptographic advantages and source-population correspondence remain inputs. [Packet primitive certificate checker](../proof/packet-primitive-certificates/README.md)

A retained observer can reconstruct the client's receipt directly from its addressed, previously observed ciphertext and the public receipt cut. It incrementally consumes the response frame and emits each newly reached receipt suffix. The first four bytes require zero hash calls. One returning SHA-256 call supplies all subsequent cuts on that instance. All 462 stopping prefixes of the six prior paired ARM64 acquisitions match the compiled generator. [Public response receipt](../proof/public-response-receipt/README.md)

After enrollment the generated responder can use actual retained read returns to select its next write and read cap. The shared FIFO handles short reads, pending issues and explicitly admitted peer EOF. Two hidden write schedules agree on the reached cut when their returned slices agree; length and payload differences keep their existing charges. The checked comparison still requires aligned source opportunities and the deployment’s key and scheduling laws. [Feedback and stopped physical returns](../proof/feedback-responder-reader/README.md)

The public simulator retains one response receiver per registered lifetime and attempt through interleavings and retries. At a stop with at most c registrations and b separately accounted consumed ciphertext bytes, it makes at most c hash calls on at most b bytes and emits at most 36c receipt bytes. For P reached SHA-256 calls on B actual input bytes the standard compression work is at most min(961P, floor((B+72P)/64)). These are computational costs of the public simulator. [Metered receipt bank](../proof/metered-receipt-bank/README.md)

For the addressed response reader, R counts positive stream-read returns after each attempt enrolls. Its exact header and body consumption sum to R. At every stop the simulator can make at most floor(R/30) digest calls, use at most floor(R/30) standard SHA-256 compression blocks and emit at most floor(6R/5) receipt bytes. These bounds need no separate body allowance. They require the response-phase connection binding and the underlying read contract. Deployment-wide traffic and machine time remain unassigned. [Receiver byte budget](../proof/received-byte-receipt-budget/README.md)

Two original encryption-privacy terms have exactly zero advantage with real keyed encryption. In signed games 132 and 136 the only allowed encryption has an empty plaintext. Its zeroing gives the same input, associated data, nonce and key, and no previous query can cause a repeated-nonce abort. On the metered resource vector this resolves signed weights 4 and 6, leaving 33 active unpriced positions of total weight 104. The two traffic privacy terms and all nine integrity tester estimates retain their original obligations. [Empty handshake encryption privacy](../proof/packet-empty-handshake-privacy/README.md)

A single public client approval can test a simulator whose prior inventory consists of opaque signed statements. Two independent continuations from the same pre-challenge software state, each making one client attempt, expose a binding collision whenever two distinct accepted nonces reuse one such statement. With M inventory slots, conditional nonce probability at most κ and charged pair probability η, their covered approval probability p satisfies p² ≤ M(κp + η). Legitimate post-challenge signing, omitted prior statements and unmatched or losing cryptographic runs carry separate allowances. The class-wide conclusion requires a realizable efficient fork, bounds for every permitted candidate and a real approval lower bound. [Single-challenge fork](../proof/single-challenge-fork/README.md)

The reference client generated its own challenge on each CPU profile. A local authority then signed the chosen release measurements, challenge and responder key. All four stock-client runs rejected the first certificate at the embedded AWS root, left the prompt unread and sent no first Noise message. The native root guard also rejects every differing first certificate for a structurally valid input bundle. These results exclude direct substitution of the local authority on this route. Successful stock-client approval still requires a valid chain and all subsequent checks. [Native approval for the reference releases](../proof/native-reference-approval/README.md)

The two traffic encryption privacy terms reduce to four full-block ChaCha20 PRF tests. Their ideal terms are zero even for an observer of the complete Poly1305 tag. On the guarded metered vector the two request tests use at most 258 block queries each and the two response tests use at most 962 each. Each tester needs its own signed time plus overhead, with associated-data coverage for the generic privacy game. The four tests have total signed weight 16. The earlier nine integrity testers retain total weight 30. Real primitive advantages and deployment time remain unpriced. [Traffic encryption privacy](../proof/packet-traffic-privacy/README.md)

An ideal client can start its dummy request from a previously disclosed addressed allocation size. The measured peer authenticates the whole incoming request before the private coordinator invokes the original model with a later cancellation callback. Its reply uses a separately authorized response size, and private release checks the held length and two distinct flushes. The third header byte can already distinguish two admitted request lengths if the public simulator has received no correlated signal. Availability of those signals and a provisioned ideal responder remains a deployment premise. [Causal ideal submission](../proof/causal-ideal-submission/README.md)

At the actual native request-write boundary, a receiver on the associated TCP connection can have just the two unread header bytes queued after reading the common two-byte prefix. The verified relay classifier uses only counter observations and approved bounds. In the selected profile 16,388 arrived frame bytes suffice to determine the third byte without knowing whether the whole frame arrived. A separate authorized full-arrival premise determines the exact size for other counts. Both CPU configurations ran the original encoder and request wrapper, checking each public test request, response receipt and return across early and late relay schedules. [Native request queue and header decision](../proof/native-request-queue/README.md)

The selected client requests CLOCK_REALTIME for attestation. A normalized time on or after the Unix epoch reaches the approval register as the exact whole second. Pre-epoch time takes the rejection branch. The observed interval covers that sample when the client and observer share a nondecreasing clock. On the legacy gettimeofday fallback, musl uses the returned buffer without checking the syscall status, so associating those bytes with UTC requires a successful provider. [Native approval clock](../proof/client-approval-clock/README.md)

Seven signed Noise key-derivation terms reduce to ordinary HMAC-SHA256 PRF tests. On the metered vector, seven extraction and thirteen expansion testers have signed weights 26 and 56 respectively. Their separate ceilings sum to 168 challenge calls, 232 local HMACs (928 SHA-256 compressions) and 5,760 random bytes. The numerical release estimate still needs HMAC advantages at each tester’s time and query budgets, together with the key, input and output interpretations. The hash-collision and PRF-ODH terms retain signed weights 28 and 12. [Noise HKDF reduction](../proof/packet-hkdf-prf/README.md)

The selected client reads private stdin after approval and offers a four-byte request header before its ciphertext. The source retry loop reveals only the remaining header demand at each earlier write. A public length interval generates exactly its forced header prefix. For 8,192 equiprobable admitted lengths, a fixed publication from one prior release can match at most 256 third-byte cuts or one complete header. The proof prices multiple legitimately observed release values and keeps deployed timing and relay visibility explicit. [Request header source view](../proof/request-header-source-view/README.md)

For the selected ARM64 encoder, the location and width of the original terminal prompt-copy store, relative to the earlier eight-byte prefix store, determine all four request-header bytes. The empty prompt takes a distinct direct instruction edge. Both CPU configurations predicted the header before the first request send for twenty public prompts apiece. The native relay queue was empty at that cut. This construction requires the fixed leakage interface to release the exact trusted-client access events in time. [Encoder access and request header](../proof/native-encoder-access/README.md)

After claims parsing, the original ARM64 client allows a nonzero document timestamp up to 30 seconds in the future or 300 seconds in the past relative to its saved whole-second clock reading. The reached certificate time checks include both endpoints for every CA and the signing leaf. Running its original path verifier on an unrelated historical AWS chain at 34 selected seconds per CPU reproduced the certificate interval. Combining the chain and timestamp gives an eligible interval from 1680004557 through 1680004860. The service-document verifier separately rejects that historical sample. UTC truth, fresh issuance and release authorization remain external. [Native attestation time](../proof/native-attestation-time/README.md)

An honest observer draws its request length after the reached prefix and tests both an early header and the terminal receipt threshold on one stopped execution. The signed advantage bound uses each arm’s own reach and denominator, along with a conditional release range and separately counted receipt-origin exceptions. Deployment rates and a uniform V1 bound remain open. [Private header and receipt observer](../proof/stopped-private-receipt-header/README.md)

Fourteen signed transcript-hash positions of weight two reduce to collisions between distinct fixed SHA-256 compression inputs. Each completed source role hashes 352 transcript bytes using 10 compression blocks. The fourteen signed time ceilings already cover 576 weighted hash calls on the metered vector. The generic collision tester also processes both submitted strings and retains its prior queries. Its exact-rational calculator preserves the public-key, length, time and real-compression security assumptions. Packet position 18 retains the joint PRF-ODH game of signed weight 12 with query arguments five and four. [Transcript-hash collision proof](../proof/packet-hash-collision/README.md)

The published private menu gives exact conditional optima when only the two completed encoder store locations, rounded to a fixed granularity, reach the simulator. With a known base aligned to the granularity, the best prediction over 8,192 choices gets 8,192 third bytes correct at byte resolution, 7,479 at cache-line resolution and 727 at page resolution. The same four-byte publications attain the respective full-word optima of 8,192, 129 and 3. The base must be independent of the private choice, and the observations must arrive by the nominated cut. [Encoder address resolution and sharp header counts](../proof/encoder-header-resolution/README.md)

The trusted client transfers the exact response allocation into its return value. Dropping the request record and temporary response workspace leaves that owner due through the caller's output borrow. Ordinary output success, error and authenticated cancellation paths discharge it when its destructor returns. The selected limits give a peak of 155,693 bytes across the named plaintext owner extents. Cleanup after asynchronous termination and physical disposal remain external. [Trusted-client buffer lifetime](../proof/client-buffer-lifetime/README.md)

Game 9’s PRF-ODH term of weight 12 now reduces to a caller-chosen-salt DH-Extract assumption with both full related-DH oracles and five ordinary HMAC-SHA256 testers of combined signed weight 60. The five testers each ask up to two queries of lengths 1 and 33 bytes. A numerical release estimate still requires a real DH-Extract bound for five target and four related queries, applicable HMAC advantages and their complete tester times. [Game 9 DH-Extract reduction](../proof/packet-odh-extract/README.md)

On a restricted post-handshake connection, a public participant emits an access-derived header before receiving the genuine encrypted request. The provisioned responder processes that packet and the authorized client releases its private record only after authenticating the flushed response and flushing its own digest. A finite coupling covers common early stops and qualified completions. A protected sender, continuing responder, timely access, corresponding keys and an actual joint law remain deployment premises. [Causal issued application](../proof/causal-issued-application/README.md)

Both ordinary client destructors for wiping vectors and returned responses now have whole-entry HOL Light proofs on the selected ARM64 bytes. A positive-capacity vector reaches the Rust deallocator entry with every capacity byte zero and its length cleared. An empty vector returns directly. Six direct calls in client main select the proved targets. The caller must supply a valid descriptor. Inlined adapter cleanups, asynchronous termination and physical disposal remain open. [Native client buffer erasure](../proof/native-client-buffer-wipe/README.md)

The application workload calculator derives the two first size-refusal masses and seven public query caps from complete original-arm populations. A verified online guard enforces those caps at the ordinary packet dispatch for every challenger. The original application evaluator consumes the signed Game 9 DH-Extract/HMAC allowance. A separate signing-registry result counts all native verifier starts, including unfinished and rejected calls. Deployment laws, program and runtime correspondence, and real primitive advantages remain inputs. [Stopped workload and application bound](../proof/release-workload-estimate/README.md)

One feedback-driven host can checkpoint and finish different established sessions in different orders. The verified bank preserves each owner and incarnation, and the issued model theorem bounds a joint observer by the first uncovered activation on each supplied ticket. Correct registration, physical byte attribution and the deployed marginal laws remain premises. [Interleaved issued applications](../proof/interleaved-issued-application/README.md)

For an authenticated Cancelled response, the checked record has ten bytes and the returned body is empty. The selected native output guard takes the error path before stdout. On normal returns from the error constructor and the error-box allocator, main passes the same moved response descriptor to its proved destructor. Its entire capacity is zero at deallocator entry. Forced termination and physical disposal remain open. [Cancelled response owner and native erasure](../proof/cancelled-client-response-wipe/README.md)

The selected service supervisor can certify that its original worker has exited after its matching wait. PID1's reap certifies only the service parent's exit. Across interruption, a conditional custody proof tracks backing generations, CPU and device aliases, and both endpoints of outstanding DMA. Releasing a generation under the proved protocol requires a separate platform freeze, completed revocations and transfers, sanitization and genuine disposition. Complete copy inventory and enforcement still require platform evidence. [Protected enclave custody](../proof/stopped-enclave-epoch-custody/README.md)

A weighted refinement connects the ordinary application's outer reference to the independently specified interleaved target. It checks original reference, matched-open, dummy packet and issued-target marginals for one observer and charges observation changes only on surviving matched rows. Both release profiles replay two-owner Snow captures. In the finite example 5 of 48 units change a private delivery with equal directional public bytes. The $37/48$ fair-guess ceiling uses explicitly synthetic primitive prices. Deployment still requires authentic joint laws, a common efficient policy and applicable primitive prices. [Common weighted experiment](../proof/joint-workload-refinement/README.md)

At an installed cut, the original returned-header participants yield the full chronological word for a common joint observer, including each private record at its recipient. Uninstalled returns and incomplete flushes retain their evidence and contribute a full unit on each affected workload ticket. The coupling and the earlier authorized request length still need a deployment witness. [Issued execution histories](../proof/issued-execution-history/README.md)

On the selected guest’s armed context-switch path, a zero pending mask can precede the last CPU’s completed local invalidation. The stopped-custody proof now accepts a named CPU alias acknowledgment after the matching final ISB on every eligible CPU, subject to stable page-table unpublication, complete CPU coverage and architectural effects. Pending DMA and device grants retain their own obligations. [Completed CPU invalidation](../proof/completed-cpu-epoch-invalidation/README.md)

A stopped-source refinement uses one public return program and one addressed observer throughout the ordinary, reached and entropy comparisons. It checks complete weighted marginals before charging each ticket once. On the 48-unit example, five model changes, two further execution changes, two refusals, one different key and one otherwise unexplained final cut give 11 additional units. The resulting 5/6 fair-guess ceiling uses synthetic prices. The release still needs actual joint source and endpoint laws and applicable primitive and runtime evidence. [Stopped entropy in the application bound](../proof/stopped-entropy-application/README.md)

Before installation, an addressed request-header prefix consists of bytes already accepted by its own writer. A pending issue adds no bytes. The verified journal gives the original stopped header reading and a private status test across interleaved owners, including terminal raw errors. Incomplete resumed exchanges still leave the private result unresolved. [Returned prefix observer](../proof/returned-prefix-observer/README.md)

**Authenticated request and model response.** Both service images have a public-entry-to-return decryption theorem for every admitted nonempty payload length and every possible tag. The matching case returns the RFC 8439 plaintext. A mismatch returns the native error and preserves the ciphertext. Each profile has its own certificate connecting its responder handshake to the first request receive key and nonce zero. The accepted local socket feeds the authenticated user slice to chat. The model loader checks the approved digest of the private 1,192,099,840-byte allocation. The prompt encoder, 28-layer decoder and renderer compute the bounded greedy response. For a matching responder send, the selected client recovers that response and its request ID, and its receipt hashes the actual responder ciphertext. [Complete public decrypt](../proof/model-decoder/TRANSPORT-PUBLIC-OPEN.md) · [Original responder](../proof/model-decoder/RESPONDER-OWNER.md) · [Framed responder](../proof/model-decoder/FRAMED-RESPONDER-OWNER.md) · [Request to chat](../proof/model-decoder/ACCEPTED-REQUEST.md) · [Model result](../proof/model-decoder/APPLICATION-RESULT.md) · [Client receipt](../proof/model-decoder/APPLICATION-RECEIPT.md) · [Encrypted model runs](../proof/model-decoder/ENCRYPTED-CHAT.md)

**Private model completion.** The scoped source ledger records Connect on admission, Submit on the first successfully queued request and Complete on an authorized delivery to that client. Complete now implies the production producer's permitted response for the submitted request and the invoked weights. An authenticated but different result is still visible in full to the environment and raises a private discrepancy. Failed flushes and retries produce no new result. Deployment still requires proof that unmatched deliveries have bounded probability and that the approved weights were loaded. [Private operations and the producer theorem](../proof/noise-packets/ideal_port_events.md) · [Actual private return and the environment](../proof/ideal-attestation/JOINT-ENVIRONMENT.md#source-of-private-results)

For a private ledger admitted through the authenticated loader and the actual client approval and second-flight checks, a qualified response now uses the selected checkpoint or supplies a concrete hash collision. The proof fixes the public checkpoint once across the ledger. In the collision case it identifies the differing loader bytes and selected bytes with the same model digest. It preserves the registered key, binding and both handshake flights. The production signature and measurement still have to identify that same release. [Selected checkpoint for qualified private results](../proof/noise-packets/checkpoint_port.md)

For every issued grant, the checked registry now equates that account's Connect, Submit and Complete history with its projection of the single shared private log. Other accounts' operations and public wire work preserve that projection. Retirement retains the submitted bytes and any authorized record, including when the client leaves before the receipt flush. Four two-owner schedules exercised distinct requests with identical request IDs. [Shared private histories](../proof/noise-packets/shared_port_history.md)

The authenticated model path and all-client registry now verify together. One public digest fixes the selected model for the entire registry. Every completed owner has a one-request history, its exact prior pending record and a successful receipt flush. The returned bytes satisfy the selected checkpoint's model contract or exhibit the distinct authenticated loader suffix that collides with it. Two ordinary Rust SHA-256 fixtures accepted their own pins and rejected both cross-selections and wrong model slots. [Registered checkpoint and actual private return](../proof/noise-packets/registered_checkpoint.md)

A source checker can identify four interleaved scheduler calls with the named request and its authorized response. For passing rows it checks both enrolled source endpoints, both ciphertexts and openings, the response receipt and all four one-use counters. It consumes the enrolled pair once. Extending this per-execution result to arbitrary deployed traffic and bounding its failure probability remains open. [Checking addressed records against the source pair](../proof/noise-packets/real_record_oracle.md)

The admitted private endpoints now record their actual request and response opens in the same interleaved history, without consuming the channel pair again. Before each backend receive, a public filter uses earlier send ciphertexts and the incoming wire to identify a unique source, absence or ambiguity. For an addressed send preceding the open, a faithful unique match proves the private plaintext equals the named record. A missing or different unique origin identifies a distinct ciphertext accepted under the enrolled directional key and nonce. Bounding that event still requires the genuine cryptographic execution law. [Live endpoint journal](../proof/noise-packets/live_record_origin.md) · [Public origin and actual opening](../proof/noise-packets/live_public_origin.md)

The scheduler permits only one response send per responder context. A client receiving a response can therefore find either one earlier matching ciphertext or none. Ambiguity is possible only for an incoming request, and requires two distinct client attempts registered to the same context that both emitted exactly those bytes. No extra cryptographic loss term is needed for response-origin ambiguity on this scheduler. Across N forwarded application calls and B incoming ciphertext bytes examined by the filter, identifying origins visits at most N² earlier rows and compares at most N × B byte pairs. Allocation, cryptography and other simulator operations have separate costs. [Uniqueness of public response origins](../proof/noise-packets/response_origin_uniqueness.md) · [Work of the public origin filter](../proof/noise-packets/public_origin_cost.md)

The same shared registry now connects the two public ciphertext matches to the client's actual private return. For a submitted grant whose receipt has flushed, if the two sends faithfully sealed their named records in order and each receive uniquely identifies its addressed send, the client gets the qualified record for its own submitted body. The proof uses the handler invocation that produced the answer. A qualified result satisfies the one selected checkpoint's response contract or identifies distinct model bytes with its approved digest. An unmatched result remains visible to the client and requires a missing, misaddressed or out-of-order event, a send that differs from its source seal, or a successful opening of a different ciphertext. The probability of these events under deployment remains open. [Source exchange and private completion](../proof/noise-packets/private_delivery_origin.md) · [Selected checkpoint and actual delivery](../proof/noise-packets/selected_private_delivery.md)

For any finite sequence of delivery calls on this shared registry, the environment sees the addressed record returned by each call. With equal public feedback, its observation differs from the newly authorized completion at exactly the calls that returned an unmatched record. Calling the same client capability again after completion produces no additional answer. [Selected delivery in the joint observation](../proof/ideal-attestation/selected_delivery_observation.md)

In the two-owner Snow fixture, a client with an all-zero request ID receives an authenticated length-mode response with success status. Its body differs from the test handler's authorized answer. The registry exposes this as an unmatched private result. With a nonzero retained ID, even a correctly opened dummy response fails the ID check. A simulator that simply delivers the decrypted dummy can therefore diverge on an honest exchange. The ideal comparison needs to deliver the functionality's authorized private answer to its owner and synchronize the public receipt decision with the same execution. [Interleaved private-return fixture](../proof/noise-packets/ideal_port_events_vectors.rs) · [Packet-game ID counterexample](../proof/noise-packets/LENGTH-DUMMY-GAME.md#joint-observations-and-remaining-alignment)

The honest ideal client now keeps its model-produced answer on the private side. Its wire client uses the approved channel and the public request length. After the dummy request and receipt flush successfully, a one-use capability releases the retained record to its original owner with the true request ID. A failed exchange releases no private record. In the local one-token test with the pinned Qwen checkpoint, the true reply to `hello` was `Hello` under the original private ID. The dummy peer sent five spaces under its synthetic ID, and the fixture checked the receipt against the ciphertext. The functionality can disclose the authorized response body length to the dummy responder. The simulator still needs to obtain that length and the other public feedback at the proper time under the deployment's joint execution law. [Ideal private completion and wire receipt](../proof/ideal-attestation/ideal_private_completion.md)

A checked product calls both the real registry delivery and the ideal private owner. When both release an answer for the same owner and true request, equal successful completion classes determine the entire record for the same weights, workspace shape and output capacity. Differing authenticated model bytes under one approved digest identify a hash collision. Two matching error classes give identical header-only records. The two sides can have different cancellation decisions. An independent run on the same private request produced the successful body `Hello` on one side and status 2 with an empty body on the other. [Real and ideal model answers](../proof/ideal-attestation/model_answer_agreement.md)

Once a response frame is selected, the approved response limit determines a precise prefix before the response length is available. Its four-byte header starts with two zero bytes for every permitted length. A negotiated limit of 1 through 229 fixes three zero bytes, and a limit of zero fixes the entire header. For every positive limit, two admissible lengths agree up to the first undetermined byte and differ there. The simulator needs public information that distinguishes those lengths in time, or must charge the resulting discrepancy. [Exact public header prefixes](../proof/ideal-attestation/public_response_header.md)

Before a positive header write, the responder may need to offer the entire suffix while the acknowledgement count is still unknown. Given a justified public reference distribution, the checked planner scores every permitted offer against every accepted chunk and selects the one with minimum conditional mismatch mass. The source length and acknowledgement count may be correlated. In a synthetic example the best single offer missed six of thirteen weighted cases. Applying this result to a deployment requires the actual conditional distribution, timely public inputs and the continuation from each resulting state. [Header offers before acknowledgement](../proof/ideal-attestation/header_deadline_mass.md)

The chosen offer can stay fixed across several writes. For any common sequence of transfer results through the end of the header, the writers disagree on at least one accepted piece exactly when their concatenated accepted bytes differ. With zero accepted bytes there is no byte mismatch. In a replay of two archived framed-service responses, a choice calibrated on the original service matched both first three-byte pieces and one complete header. These cuts come from the public relay recordings. [Committed header over multiple writes](../proof/ideal-attestation/committed_header_writes.md)

After the registered source writer accepts the fourth response-header byte, the ideal responder can obtain the body length from that public transfer. The scheduler checks the source attempt and context at enrollment, issues a permit for that one responder, and refuses duplicate registration and replay. Two concurrent local Noise sessions shared a private request ID. One delivered the model answer `Hello` and the other a rejection, with lengths five and zero obtained from their respective public headers. The conditional construction still needs the source and simulated observations to agree up to this boundary. [Scheduled release after the public header](../proof/ideal-attestation/scheduled_ideal_release.md)

For a scheduled model invocation, the true request, loaded weights, workspace dimensions, output capacity and the remaining sequence of authorized cancellation decisions determine both the completion status and how many times the producer polls. Two ready producers starting at the same position in that schedule return the same output for those inputs even when their earlier call histories differ. If the schedule runs out of decisions, the port marks the result unavailable and withholds delivery. A live deployment must still supply the authorized decision when each poll occurs. [Producer status and poll count](../proof/ideal-attestation/producer_status.md)

The original producer records each Boolean returned by its cancellation callback in the proof. For two qualified deliveries to the same owner, the same true request, workspace shape, output capacity and sequence of observed callback decisions determine the completion and the whole private record when both producers load the same approved model. If the loaded bytes differ under the same digest, the proof identifies a hash collision. The application still needs to relate the actual polling decisions of the two executions under its deployment schedule. [Original callbacks and private deliveries](../proof/ideal-attestation/recorded_producer_agreement.md)

The two producer invocations can now derive their common poll history from one addressed enrollment. If each reached call uses the same rule on the already consumed prefix, the producers stop at the same poll and return the same private record under the model and delivery conditions. A checked gate distinguishes exhaustion from an authorized cancellation before encoding. On a missing decision it closes without releasing a record. On an authorized cancellation it encodes status 2. Deployment must connect its real poll source and ideal reader to the same authorized rule and use this gate on the release path. [Enrollment, callback agreement and exhaustion](../proof/ideal-attestation/enrolled_callback.md)

A registered worker’s observed poll return can now authorize a model callback at its actual call site. The first reader claims a one-use token for that worker and ordinal. A second reader can use the published decision. In the checked sequential execution, both readers use the same checkpoint and request. When both return a record, their private records agree. A reader that reaches a missing decision withholds its record before encoding, even if the other reader later receives that decision. Qualifying concurrent executions still requires their actual worker registrations and event timing. [Addressed public returns and private model records](../proof/ideal-attestation/addressed_callback.md)

The finite application bound now charges a missing callback exactly where it first changes an addressed private delivery while public observations still agree. If the other private deliveries match and both qualified producers have compatible public decisions, equal decoded weights and aligned inputs, the private cost is bounded by the probability that only one producer withholds. The general bound also accounts for different qualified records, checkpoint collisions and unrelated private traffic. A deployment still needs those probabilities for its workers. [Callback timing and private first differences](../proof/ideal-attestation/callback_private_loss.md)

The source writer, dummy responder and two private owners can now run together from a partial response header through delivery. At the fourth accepted byte, if the header and owner match the enrolled ciphertext and the relay faithfully delivers the response, the permit gives the true body length. When both owners receive aligned completions under the model comparison, they receive the same private record. When the client receives the frame the dummy peer emitted, its receipt hashes that frame’s ciphertext. The correspondence between the public writer and the enrolled source execution remains a deployment premise. [Public header through private delivery](../proof/ideal-attestation/paired_length_release.md)

In this same header-to-delivery execution the two actual callback histories determine whether either producer cancelled. With qualified deliveries, aligned recipient, true request, capacities and header, agreement on whether cancellation occurred gives identical records for the same checkpoint bytes. If both producers cancelled, both owners receive the same ten-byte cancellation record and the public permit has zero body length, even for different loaded model bytes. The callback histories are private proof witnesses. [Public header and actual callbacks](../proof/ideal-attestation/recorded_header_agreement.md)

**Receipt decisions.** The selected client carries T1 from its own Split into its first request seal, retains T2 and its request ID, and opens the response on the same socket. Both calls use nonce zero and empty associated data. The request seal produces the RFC 8439 ciphertext and tag for all 61,441 admitted plaintext lengths. The response open returns its plaintext on a matching tag. Both service images carry their own T1 and T2 through the opposing operations and hash the sent ciphertext on that worker’s socket. The client attempts a receipt for a valid record with the expected request ID, including a valid nonzero status. Each responder compares the 32 received bytes with the digest of the ciphertext it sent on that socket. All three linked SHA-256 routines have a numerical proof for every admitted response length. When a short receipt has been completely read, the responder hashes that same ciphertext and then rejects the length. The observed scheduler step accounts for this work once. In a protected conversation, the hash input is the ciphertext returned by its authorized responder-send operation. The private owner can retrieve its validated response only after the client’s successful local receipt flush. Paired ARM64 runs used the same request ID on two sockets. Each native client received its own model answer and each worker accepted its own receipt. Exchanging the encrypted responses made both clients reject. Exchanging only the receipts made both workers reject. The shared Rust scheduler with an independent Snow implementation reproduces all 66 recorded frames, 986 relay writes and both private results. These runs begin with approved peer inputs on local sockets. [Native relay correspondence](../proof/noise-packets/native_relay.md) · [Concurrent native sessions](../proof/model-decoder/interleaved_peers.md) · [Client keys and socket](../proof/model-decoder/client_transport_handoff.md) · [Numerical request seal](../proof/model-decoder/client_request_seal.md) · [Service keys and socket](../proof/model-decoder/service_transport_handoff.md) · [Native authenticated client open](../proof/model-decoder/client_response_open.md) · [Private owner](../proof/noise-packets/protected_conversation.md) · [Receipt work on the same conversation](../proof/noise-packets/protected_receipt_work.md) · [Client validation and private result](../proof/model-decoder/client_application_verdict.md) · [Native responder receipt](../proof/model-decoder/service_receipt.md) · [Numerical digests](../proof/model-decoder/response_digest.md) · [Scheduler observations](../proof/noise-packets/service_receipt_observation.md)

**Private conversations.** Admission checks both public handshake flights against the unique addressed attempt and moves the two concrete source endpoints from its resident slot. Under the stated primitive laws their opposing keys agree and all four initial counters are zero. Multiple admitted pairs share one scheduler. An operation preserves every other pair’s private record, wire buffers and reference to its own ciphertext. The admitted client can collect only its own response after its successful local receipt flush. In the encrypted schedules a wrong receive counter or another request ID suppresses the receipt. A failed flush can withhold private delivery even after the service accepts the receipt. The registrar’s handoff of each private capability to its intended principal still needs to match the deployment. [Resident admission](../proof/noise-packets/resident_admission.md) · [Shared private conversations](../proof/noise-packets/shared_conversations.md) · [Private caller authority](../proof/noise-packets/private_ports.md) · [Protected encrypted schedules](../proof/noise-packets/APPLICATION-SCHEDULER.md)

**Real and ideal experiments.** A candidate measured responder authenticates a length-generated request and seals a length-generated response on the same retained transport. Its client uses the authorized public request length, validates the response and hashes the received ciphertext. After a first-flight key-class miss and successful second-flight flush, a registered external client can use the keys actually released by the game and a one-use grant for its authenticated request. For an unregistered peer the public-model responder uses those keys and digest-checked weights to compute a response from the request it actually opened. At each cancellation poll it asks for one currently authorized scheduling decision. A missing decision suppresses the response. The released response records at most 2,304 issued poll observations. Assigning an unregistered transcript to the ideal client operations and matching the joint schedule in both worlds remain open. [Measured responder](../proof/ideal-attestation/MEASURED-PRELUDE.md) · [Length-only client](../proof/ideal-attestation/CLIENT-WIRE.md) · [Registered external client](../proof/noise-packets/external_continuation.md) · [Public-model responder](../proof/noise-packets/public_external.md) · [Ordered public cancellation](../proof/noise-packets/scheduled_external.md)

**Composition bound.** The adaptive observer may stop on any public prefix. Given `K` public commands, `E` contexts and `C` eligible initiator attempts, the verified adapter makes at most `min(K, 4C + 3E)` submissions to the seven Noise traffic ports. The composition theorem charges a discrepancy between the measured handshake executions, one joint observation discrepancy per traffic arm, and a shared-bit Noise bound once across all sessions and directions. A deployment-specific bound requires one feasible driver that realizes both complete game distributions, including retained private state, byte prefixes, timing, accesses, resource use and failures. [Replicated Noise game](../proof/noise-packets/LENGTH-DUMMY-GAME.md) · [Driver query bounds](../proof/noise-packets/QUERY-BUDGETS.md) · [Composition theorem](../proof/ideal-attestation/CONTINUATION.md)

**Cancellation during inference.** Both pinned services poll the producer's captured descriptor. From the inline generation check and the out-of-line callback, the native proof reaches the Linux `ppoll` instruction and follows its return. A kernel error or any returned event bit in `0x2038` cancels generation. Across repeated native calls, a readable local socket returned false and peer write shutdown changed the next observation to true. The generic source generator makes at most 2,304 cancellation queries per invocation under the production limits. A completed response with `g > 0` generated tokens after an encoded prompt of `p` tokens takes exactly `p + 2g` queries. The bound also holds at the issue of each query in an interrupted prefix. A complete simulator still needs the order and timing of these observations in each arm. [Source query bound](../proof/model-decoder/generation_poll_budget.md) · [Cancellation proof and replay](../proof/model-decoder/cancellation_poll.md)

The public computation for an unregistered client now consumes only the completed poll observations of its registered worker, in order. Each emitted answer carries one observation per model poll. Two simultaneous QEMU workers running the framed image's callback drove independent continuation and cancellation decisions through the model, encrypted responses and receipts. Correct association of a worker with its connection and timely access to its public observations remain deployment premises. [Native observations and two-worker replay](../proof/noise-packets/poll_observations.md)

**Integrated software gate.** At clean commit `0d334039`, all 49 required Linux x86-64 groups passed with the pinned model. The application release verifier ran eight tests and the encrypted integration ran its exact named case once. The archive retains the canonical receipt, all 49 command logs and eight component receipts. From this commit through `f213fd4` the sources in `src`, `tee/src`, `tee/nitro/src`, `tee/boundary/src`, `tee/producer/src` and `tee/vendor`, along with their listed Cargo manifests and lockfiles, are unchanged. At `9a01ad8` and again in a clean local build of `f213fd4`, the encrypted integration ran with the pinned weights, the production Snow resolver and a test attestation authority over a Linux socket pair. It returned `2 + 2 = 4.` on success and a cancelled status with an empty body on the second session. The later runs cover that named case. [Latest targeted integration](evidence/encrypted-model-f213fd4.json) · [Latest build and test log](evidence/encrypted-model-f213fd4.log.gz) · [Earlier encrypted integration](evidence/encrypted-model-9a01ad8.json) · [Integration log](evidence/encrypted-model-9a01ad8.log.gz) · [49-group result](evidence/linux-software-gate-0d33403.json) · [Receipt and raw logs](evidence/linux-software-gate-0d33403.tar.gz)

The earlier clean Linux x86-64 software gate passed all 48 required groups at source `2b00cd5`. The archive contains the canonical check receipt, all 48 group logs and eight component proof receipts. The encrypted real-model integration ran as its own group. The later source comparison at `e217964` identifies three additional proof-only boundary modules, an inventory update and erasure documentation in the listed paths. On that revision the inventory verified 115 source files and rejected all seven negative fixtures. Both independent application replays matched the reports for their respective ARM64 images byte for byte. The 48-group result applies to the earlier recorded commit. [Gate results and hashes](evidence/linux-software-gate-2b00cd5.json) · [Raw receipt and logs](evidence/linux-software-gate-2b00cd5.tar.gz)

Whole-session erasure still has an identified obstacle. The two service images retain 8,168 bytes on retired decoder stack. A separate experimental ARM64 candidate computes all 151,936 logits and appends all 57,344 cache words for a full 28-layer step. On that same binary, each of the 672 heads clears the full 512-byte normalization scratch, which remains zero at the 56 helper returns. At the public chat return, at least 413 of those 512 bytes are zero. Across paired runs with the same public layout and incoming saved vector values, all 512 agree. The experiment requires protection until safe disposal by the platform. [Stack through session return](../experiments/head-scratch-wipe/SESSION-LIFETIME.md) Release specialization requires the operator's trusted client, signed release manifest, EIF measurements, and evidence of hardware attestation and teardown. [Decoder lifetime](../proof/model-decoder/README.md) · [Scratch-clearing candidate](../experiments/head-scratch-wipe/COMPLETE-STEP.md) · [Signed release and trusted-client verifier](../tee/RELEASE.md#match-the-signed-release-to-the-arm64-application-proofs)

## Earlier software baselines

The [2026-11-27 recorded evidence](evidence/crypto-reuse-2026-11-27.json) covers:

- All 40 required local software check groups for the recorded source snapshot,
  including 255 runtime test executions. This was an unsigned development run with dirty
  source allowed and the real-model test omitted.
- Four source obligations for the candidate AEAD buffer bridge and rejection of
  17 semantic mutations, plus 13 separate candidate-adapter runtime tests.
  Native AEAD, wiping and allocation contracts remain premises.
- All four pinned upstream x86-64 ChaCha20-Poly1305 theorem comparisons, and both
  full correctness and architectural safety theorems for the pinned ARM64
  X25519 object. Production crypto dependencies are unchanged.
- A conditional computational Noise model and limited arithmetic machine proofs.
  The recorded service machine pilot covers eight arithmetic leaves, 68 of
  611,096 executable bytes; 1,710 function symbols are uncovered. The default
  optimized service has zero certified bytes in this machine track.

SHA-2 replay is resource-incomplete: its library build crossed the configured
20 GiB sampled process-tree footprint guard before any of twelve theorem
comparisons started. This is neither a failed theorem nor a measured minimum
memory requirement. A Linux replay handoff is prepared in local generated
evidence; the tracked [replay instructions](../proof/crypto-reuse/README.md)
remain available in a fresh checkout.

The older clean baseline at `2f5991e` includes encrypted real-model testing;
it does not cover the later assurance changes. Every receipt applies to its own
source, tools and artifact identities. A documentation update or a new commit
does not refresh an old receipt. The compact checked-in summary records results
and hashes; it is not a proof certificate or a substitute for the local logs.

The later Linux release-mode integration ran the pinned Qwen3-0.6B weights
through the encrypted client and service at `52d455f`. The exact Cargo gate
case and a separate invocation of its test executable both passed, covering
normal inference and cancellation. Both used an in-process attestation
authority. [Encrypted model run](evidence/encrypted-model-linux-2026-11-28.json)

## Production cleanup proof

On both selected ARM64 service images, a matched receipt preserves all 8,168 retired decoder bytes and the 88 zeros known at the receipt decision through entry to the connected-close instruction. On an ordinary failed write/read, short receipt or mismatch, the guaranteed preserved prefix is 8,072, 7,880 or 7,688 bytes for allocator pages of 4, 16 or 64 KiB respectively. These prefixes retain 64, 56 or 0 of the earlier known zeros. If the small error allocations use already available slots, the whole interval survives on failure as well. The proof resolves the actual provider destructors, NSM close and bounded allocator recursion. It assumes a stable disabled NSM log filter, no active AIO, ordinary cancellation state and valid separated allocator and kernel mappings. Reset and workspace destruction leave these bytes intact. Subsequent disposal remains a platform obligation. [Receipt-to-close worker lifetime](../proof/worker-lifetime-continuation/README.md) · [Final reset and workspace cleanup](../proof/decoder-return-lifetime/README.md)

If cancellation is enabled and pending at the later connected close, both selected service images retain all 8,168 close-entry bytes through entry to the last thread’s Linux `exit_group(0)` syscall. Either receipt outcome can reach this conditional path with the earlier page-specific bounds and known-zero counts. The deepest cancellation stack access is 352 bytes below session SP, 2,496 bytes clear of the retired interval. The exit horizon requires a sole thread, empty cleanup and clean thread-specific data, uncontended runtime state, quiescent linked stdio and ordinary signal-mask syscall behavior. The proof also reaches the stdio finalizer entry without using stdio state. It credits zero additional erased bytes. If the kernel terminates the worker and A-WAIT supplies its exact-child reap, the service supervisor requests POWER_OFF and parks on return. The packaged PID 1 has its own RESTART path. Successful disposal and A-TEARDOWN remain external requirements for protected epoch pages. [Cancellation and the retired interval](../proof/cancelled-worker-lifetime/README.md)

In the pinned public Nitro ARM64 kernel, the workers’ ordinary cancellation syscall reaches group exit. On the reached memory-release path, the kernel clears the current task’s userspace address-space pointer and drops a reference to the same address space. A remaining user keeps that address space live. For the last user, the native VMA walk issues a page-range unmap request covering all 8,168 retired bytes if the ordinary stack VMA in this address space contains the earlier interval. Final page-table state, other mappings, physical erasure and restart isolation remain open. The reference receipt identifies the published kernel exactly. Applying it to a deployment requires matching the guest kernel and service in its measured image. [Guest kernel worker address-space exit](../proof/guest-worker-exit-mm/README.md)

For a reached ordinary resident 4 KiB user stack page in that same guest kernel, the three-level table walk selects its eight-byte PTE. Under the stable-table and ownership conditions, the native successful exclusive store writes zero there, preserves the old descriptor in the kernel frame and updates the TLB gather range. The 8,168-byte interval intersects two or three pages. Each requires a matching reached cursor and present normal leaf. At the two inspected full-address-space cuts, the range-return branch bypasses its TLBI loop and the TLB-only helper issues no TLBI. Revoking cached or aliased access, safe reuse and physical erasure remain separate obligations. [Ordinary present worker PTE](../proof/guest-worker-present-pte/README.md)

In the same published guest kernel, a completed serialized ASID rollover clears the active-context tokens for the possible CPUs and arms both 64-bit pending-mask words. On the first eligible activation of a different ordinary user address space, an armed CPU issues local `TLBI VMALLE1` and the ordering barriers before it installs the incoming ASID and page-table root. The original fast path can switch without an invalidation. A fresh first-candidate allocation preserves previously reserved even/odd ASID pairs. The local result requires the checked CPU, runtime state and architectural TLBI/ASID behavior. It establishes no remote-CPU flush, revocation of other mappings, safe reuse or physical erasure. [Worker ASID rollover and context switch](../proof/guest-worker-context-switch/README.md)

For an ordinary EL0 write fault to a missing private anonymous page in the same guest, the kernel clears the newly allocated 4 KiB frame before it publishes a non-global user PTE for that exact frame. A competing occupied PTE survives the locked recheck. This supplies the non-global property for hardware fills from this descriptor. Applying the zero-before-publication result to a retired worker frame requires actual allocation of the same frame, architectural DC ZVA and barrier effects, suitable memory and no intervening writes. The signed EIF projection matches the kernel and service and leaves the worker fault unobserved. Copy-on-write, aliases, remote TLBs, DMA, general reassignment and physical erasure remain open. [Guest anonymous stack-page publication](../proof/guest-worker-anonymous-pte/README.md)

On a reached singleton full-mm batch, the measured guest drops the retired stack page’s counted reference. A surviving reference leaves the page off the free list. On the ordinary last-reference arm, the original metadata enters the current CPU’s hot free-page list. If a later order-zero fault allocation actually selects the intact head on the same CPU, zone and migration class, the allocator removes it, restores the reference count to one and returns the identical PFN through the original calls to the page-clear routine. The signed projection carries the separate clearing, hardware and noninterference premises. A stopped prefix may end before reuse or before zeroing. No actual reallocation, other-alias revocation or physical erasure is observed. [Worker page release and subsequent allocation](../proof/guest-worker-page-release/README.md)

The stopped epoch-handoff rule checks the full 8,168-byte retired interval across two or three virtual pages. Every retired address must identify its original frame. A shared frame can use one matching final-release, allocation and whole-page clear, while another physical frame still awaiting any milestone keeps the interval pending. The stage-1 theorem excludes translations throughout the matched pre-handoff suffix. Deployment authorization also requires complete observations, architecture and external access controls and independent disposition of the rest of the epoch. Neither reference selection records such an authorization. [Stopped retired-epoch handoff](../proof/retired-epoch-handoff/README.md)

A shared custody book checks every active worker’s physical inventory before admitting a handoff of the retired stack interval. Another live worker’s claim blocks the whole transfer. A successful transfer retires its epoch and records the recipient and the actual allocation position on a common tape. The position distinguishes successive PFN incarnations even if their numerical lease labels repeat. This conditional theorem requires complete enrollment and physical observations, stage-1 and external access controls, and separate disposition of other private memory. Neither release records a live handoff or a joint disposal of shared frames. [Interleaved worker custody](../proof/interleaved-epoch-custody/README.md)

On the qualifying cancellation path in both selected services, the retired decoder interval contains three known nonzero bytes at the first `exit_group(0)` request. They belong to a saved public return address. With a matched receipt, 93 bytes have known zero values. On the ordinary 4 KiB frame-error, short-receipt or mismatch path, 69 do. Private-value recovery, a deployed cancellation and physical disposal remain unobserved. The custody proof requires a later return from clearing the same registered frame before reassignment. [Native cancellation word and custody](../proof/cancelled-worker-return-word/README.md)

On a qualified last reference and a later allocation of the same hot-list frame, the selected guest kernel returns to the original anonymous fault with all 4,096 bytes architecturally zero. The proof carries the original worker PTE and frame through both allocator returns and the actual clearing wrapper. At every earlier stop only completed DC ZVA blocks have clear credit. The saved public word can already be zero before the page is fully covered. This conditional result requires the native allocation, architecture and noninterference premises. Reallocation, whole-epoch disposal and a successor publication remain unobserved. [Reclaimed worker frame and clearing prefixes](../proof/guest-worker-reused-frame-clear/README.md)

For the two selected ARM64 service images, the retired decoder stack interval has the same 8,168 bytes at the checked response I/O exits as at response-write entry. This extends the 88-byte zeroing guarantee through the certified paths. The other 8,080 bytes still lack a zeroing guarantee. [Retired stack during response I/O](../proof/retired-decoder-response-write/README.md)

On both selected ARM64 images, all 8,168 bytes of the retired decoder stack interval retain their final decoder values through bounded-chat return on the covered ordinary paths. Upon normal response sealing, at least 256 old bytes have been overwritten and at least 88 are zero through entry into the worker's response write. This leaves 7,912 bytes without demonstrated overwrite and 8,080 without demonstrated zeroing at that boundary. The result assumes the checked last successful step, separated live ranges and returning helper calls. [Native stack lifetime through response write](../proof/retired-decoder-boundary/README.md)

The [compiled HMAC caller theorem](../proof/native-wipe/hmac_entry.ml) spans
function entry to normal return. It proves both 64-byte pads zero and restores
the incoming stack pointer, X19, X20, frame pointer and link register. It
requires a valid native hash receiver at entry and a normal-return and frame
contract for each of the two actual hash calls. The linked production SHA256
path still needs to discharge those premises. Proving that a cleared pad is
never read before frame release also requires a separate access-trace theorem.

The [entry-to-return replay](evidence/hmac-entry-contract-2026-11-27.json)
covers 292 conditional caller bytes plus 36 helper and wipe-adapter bytes in
one Linux ARM64 ELF. The [earlier local replay](evidence/hmac-posthash-2026-11-27.json)
established the call-site lemmas and pad zeroing from the second hash return.

The Linux [native hash proof](../proof/native-wipe/HANDOFF.md#linked-resolver-and-hash-proofs)
connects the SHA256 selection byte, resolver result, receiver field offsets,
and method-table slots to the linked image in separate ARM theorems. It also
proves the reset method's initialization and normal return, and the adapter's
final digest copy and register restoration. The latter theorem establishes
that the digest remains in the released adapter stack. Composing the whole
hash still requires BLR semantics, input and result method frames, and the
receiver's lifetime across calls.

The [fresh dispatch replay](evidence/hash-dispatch-2026-11-27.json) closed
25 theorems, including 13 for the linked SHA256 path. The recorded result is
specific to its Linux ARM64 ELF and the stated entry conditions.

The separate [native-wipe checker](../proof/native-wipe/README.md) targets the
actual `clear_bytes` helper and Noise wipe adapter in the default Linux ARM64
service: 24 and 12 instruction bytes. Its four HOL theorems establish zeroing
of the supplied initialized slice, the stated return/register/memory frame,
and a modeled architectural access trace with no data reads or stores outside
that slice. The trace depends only on public addresses and length. Acceptance
requires a fresh service build, authenticated HOL/ARM sources, theorem replay,
and unchanged source/tool/artifact checks.

The [2026-11-27 cleanup evidence](evidence/native-wipe-2026-11-27.json) records
a successful fresh replay and independent hash validation: **36 of 614,360
executable bytes**, with 1,708 function symbols still uncovered. A valid
nonzero-store mutation was rejected by the zeroing proof. The change also passed
32 checker tests, 23 release-gate tests and 52 focused release runtime tests;
the complete release gate and Nitro hardware acceptance were not rerun for this
snapshot.

This reduces a specific native-cleanup obligation. It does not prove that every
caller supplies the required slice, that every secret copy reaches this helper,
or that destructors, spare capacity, abnormal termination and platform disposal
are covered. It supplies no speculative-execution or physical-erasure theorem.
Coverage belongs to this separate default-service artifact and must not be added
to the older arithmetic artifact's byte count.

## Linux ARM64 client candidate

The pinned client’s OpenSSL signature inputs now have a native allocation proof for the two signature halves and the borrowed digest scratch number. The proof follows each allocation request to libc and distinguishes which descriptor the caller owns when an allocation fails. The three imports together request at most five libc allocations and 192 payload bytes when the ordinary successful inversion uses its checked operand layouts and owned storage. The digest occupies bytes 48–71 of the initial pool. Inversion writes its result into slot 1 and borrows slots 4 and 5, preserving the zero-valued digest in slot 2. [Native digest lifetime](../proof/client-p384-digest-lifetime/README.md) [Native P-384 signature input allocation](../proof/client-p384-signature-input/README.md)

The successful ordinary client order inverse is checked for every admitted signature scalar. HOL Light composes the two actual operand sources at all 486 Montgomery calls, the linked conversions and the group-order primality certificate. At the two modular products the inverse can have six physical limbs and fewer significant limbs. Both consume its original value and pass the normalized digest and signature scalars to the point multiply. The result carries the checked storage, success and ABI premises. [Native inverse and scalar arguments](../proof/client-p384-native-contract/README.md)

At the following EC point multiplication, the checked native signed-digit rows and odd-point tables yield `[u1]G + [u2]Q` in the exact output passed to the X-only affine getter. The typed status theorem uses the same raw output at the following affine square, order reduction and final comparison. For admitted r and s, it advances exactly when the computed point is finite with affine X modulo n equal to r. It includes a populated accumulator that cancels to infinity. It retains the native point-representation, storage and successful-helper premises, including all six field operations of coordinate blinding. [Native point combination](../proof/p384-native-point-combination/README.md)

The private blinder imports the exact 48-byte RNG reply. It compares at most 99 returned draws during one range call and gives up before comparing the hundredth. A range failure returns the original point and flag. A retained nonzero reply supplies the exact scalar for the six field operations. Across retries, its reused destination can request limb growth at most once, for at most 48 bytes. With the checked post-draw storage conditions, the combined bound is 472 requested limb bytes plus 48 bytes per attempted temporary allocation. RNG quality, eventual termination, successful field storage and deployment remain separate conditions. [Private coordinate blinding](../proof/client-p384-native-blinding/README.md)

The preceding successful batch normalization has already reserved six words for each blinding temporary, twelve for the first nested product, and the additional record and frame indexes needed by the short square. This removes draw-destination growth on the reached caller path. After a retained draw only X, Y and Z can require expansion, at most three ordinary requests of 48 bytes. If they already have that capacity, or each missing buffer has an available ordinary musl class-three slot under the checked heap conditions, all six field calls complete and preserve the represented point. The archived signature runs each required one such slot. [Reached blinding workspace](../proof/client-p384-blinding-reserve/README.md)

The selected private CTR provider forwards one original 48-byte output block when its reported maximum is at least 48. On all six archived signatures per CPU it reported 65,536. For the full-alphabet benchmark, assuming complete, conditionally uniform 48-byte replies on live requests, every retained nonzero scalar is equally likely at each finite horizon. The chance of exhaustion by any such horizon is below 2⁻²⁵³⁴³. Separate weighted-history bounds accommodate failed or correlated replies under weaker local byte-mass conditions. Actual entropy, provider availability and elapsed time remain open. [Private retained draw](../proof/client-p384-retained-draw/README.md)

The actual AES-256 generator produces three distinct encrypted counter blocks and uses three further blocks for its new key and counter. With the checked EVP storage and AES permutation contracts, it cannot emit zero, and the blinder has at most 100 returning attempts regardless of entropy quality. A uniformly selected 48-byte word can contain repeated blocks. Thus the full-alphabet benchmark above cannot be the literal native one-key output law. For the alternative law of conditionally uniform ordered distinct triples, the retained scalar is uniform over the supported field subset only. Its range-exhaustion probability is below 2⁻²⁸⁵¹², with no production seed or scheduling claim. [CTR block state and scalar support](../proof/client-ctr-block-state/README.md)

A restricted ideal-cipher proof now accounts for the next AES key being derived from the same call that returns the scalar candidate. With one independent uniform permutation per key, a fresh initial key, F additional fixed reserved key labels and no other queries or reseeds, the native source’s scalar, waiting and exhaustion event probabilities are each within `(100F+5050)/((2^128−3)(2^128−4))` of the distinct-triple comparison. At F=0 the additive error is below 2⁻²⁴³. This bound covers reused keys and output-dependent continuation. Relating AES and real seed generation to that experiment remains open. [Key reuse and the finite ideal-cipher bound](../proof/client-ctr-rekey-law/README.md)

When the first scalar is in range, the source returns it before a rekey can affect this invocation’s outcome. Only the fraction `O/T` of first triples that are over range can contribute to the source event error. At 100 returning draws and F=0, the checked additive error for each scalar, waiting or exhaustion event is therefore below 2⁻⁵³¹. The separate key-collision estimate remains below 2⁻²⁴³. [First-return scalar bound](../proof/client-ctr-first-return-law/README.md)

All twelve archived signature runs reseeded the private generator inside the 48-byte EVP draw. Each child compared its cached parent counter of zero with the returned counter of two. It passed the parent’s 32-byte allocation to its CTR reseed update, cleaned it up, and then reached the 48-byte output callback. The verified gate also checks the process ID, request count and clock. Under the other stable gate conditions, an enabled request threshold of at least 101 suffices for the next 99 draws after this reseed and first successful output. For a returning AES-256 derivation with that 32-byte parent seed, the selected client computes three chained block encryptions Y, Z, W under the key derived by its twelve compression encryptions. It XORs the first two with old-counter outputs to install the next key and XORs W with the third to set the next counter. Given the complete causal ideal-cipher query history, the next key has a computable probability c of hitting the reserved labels, including prior uses of the expansion key. Scalar-interval, waiting and exhaustion probabilities over up to 100 returning draws have two-sided error at most c+(1−c)δ, where δ is the first-return bound for a fresh starting label. Earlier queries can force c to one. Applying a numerical bound to a deployment still requires a bound on its reached histories, the AES replacement and control of other queries and later reseeds. [Post-reseed key and scalar law](../proof/client-ctr-post-reseed-law/README.md)

For the returning reseed on the selected ARM AES implementation, the original ECB and CTR hardware key installers produce all fifteen AES-256 round keys at context offset 192. The ready ECB update path carries the exact buffers through EVP and the provider to FIPS 197 one- and three-block encryption, including the in-place compression calls. All twelve archived client runs used this path. Universal application still requires the ready context, ownership of the installed schedule between operations and ARM AES capability. CTR streaming, real-to-ideal AES replacement and entropy remain separate. [Selected physical AES-256](../proof/client-reseed-aes-physical/README.md)

For a returning 48-byte draw from ready AES-256 contexts, the trusted client's original CTR provider, physical kernels and IV refresh now cover the first three full-width counter encryptions. The next two blocks form the key actually installed into both ECB and CTR contexts and the sixth is the next DRBG counter. All twelve archived draws selected the base hardware kernel. The alternate EOR3 implementation also passed direct SP 800-38A tests. This result assumes live, matching cipher state at entry and leaves entropy and real-to-ideal AES replacement open. [Native private draw streaming](../proof/client-drbg-ctr-stream/README.md)

After the child's returning reseed, the native epoch lookup and cleanup leave both installed 244-byte schedules intact until its first 48-byte draw. On the selected hardware path the original forward function has a checked left inverse for every fixed round-key table. The three output blocks are distinct and the P-384 range reader uses at most 100 returning attempts, even when successive draws use unrelated tables. Twelve archived signature executions identify the same buffer at import and the same BIGNUM at coordinate encoding. Ordinary allocation ownership and clock effects remain premises. [Reseed-to-scalar continuity](../proof/client-reseed-scalar-continuity/README.md)

The selected child initializes from 48 original parent-generated bytes and a 29-byte default personalization. The native derivation and all 27 AES-256 block inputs determine its initial key and counter. Four public test inputs on each CPU reproduce the first 144 state and output bytes. Twelve original signature runs reuse the initial ECB schedule storage at the subsequent 32-byte reseed. The proof assumes live provider methods and returning allocation, parent generation and clock services. The parent seed retains an unspecified distribution. [Initial private CTR state](../proof/client-ctr-instantiate/README.md)

The selected ready parent derives a working key and counter from its old state and eight little-endian bytes containing its own address. It writes three distinct AES blocks directly into the child's initial seed allocation and reuses all 48 derivation bytes for its own successor. A failed generation clears the provisional output. Twelve historical signatures took this parent path, and eight public boundary runs matched the seed, the parent successor and the resulting child state. The repeat-block event has zero probability on a qualified returning seed, versus (3B−2)/B² on uniform 48-byte strings for B = 2¹²⁸. This bound pertains to the internal seed and requires no production entropy estimate. [Origin of the initial parent seed](../proof/client-ctr-parent-seed/README.md)

In the archived ARM64 client `4c470499`, the OpenSSL primary generator first requests 48 bytes from Linux. The selected OpenSSL seed source XORs the primary context address into the first eight bytes and passes that allocation to the primary initializer. The provider reports a fixed strength of 1,024, while the pool credits eight bits per returned byte. On the direct syscall route at most 144 returning calls can precede completion or fallback. The checked address mask preserves every conditional point mass up to relabeling at a fixed address. Kernel entropy, fallback availability and the resulting child distribution still need independent evidence. [Primary seed source](../proof/client-ctr-primary-source/README.md)

After an incomplete direct seed read, the archived client’s cold OpenSSL path on Linux 4.8 or later declines device collection when its readiness-marker lookup fails. A previously ready source can collect the remaining bytes across four device slots while preserving the direct prefix. The combined bound is 156 returning data-collection calls. An older-kernel readiness wait may retry indefinitely. For the internal returned seed-or-failure outcome, suppressing device recovery costs exactly its success probability, which is unknown on the client host. [Native device fallback](../proof/client-ctr-device-fallback/README.md) [Native reseed and entropy handoff](../proof/client-ctr-reseed-transition/README.md)

The original affine getter’s ordinary square is verified for every field input through six words, including its wide division by the field prime with the numerator also serving as remainder destination. Given the correct projective group result, completed value-preserving blinding and the stated storage and helper conditions, a finite point reaches the ES384 continuation exactly when its affine x modulo the group order equals the signature’s r. Infinity returns −1 from OpenSSL. Both CPU profiles also exercise a finite x=n+2 and a cancellation to infinity. [Field square and verifier decision](../proof/p384-affine-verdict-bridge/README.md)

The selected P-384 signature callback now has four separately identified scratch descriptors through its scalar-processing continuation. The native proof covers the three initial allocation requests, successful initialization and the normal allocation-failure branches. The paired scratch proof accounts for a pool block that is full or has one available descriptor. [Native signature scratch pool](../proof/client-p384-context-pool/README.md)

The recorded client with checked P-384 inputs is a static ARM64 Linux/musl
executable. An independent clean build reproduced all 5,138,936 bytes.
Its profile binds the entire file, 18 linked functions and the
direct calls from the Nitro signature adapter through the Rust OpenSSL wrapper
to `ECDSA_do_verify`. A separate check binds the client’s secp384r1 curve
selection and proves that both indirect branches preserve their arguments and
reach the linked OpenSSL arithmetic entry for the default object layouts.
Six authentic AWS signatures traversed that route in the production adapter.
At that entry the linked scalar checks admit inversion exactly when both
signature scalars lie in `[1,n−1]`. For a 48-byte digest the callback then
tests the ECDSA equation under its arithmetic helper contracts. Proving the
native implementations of those helpers, runtime configuration and operator
approval remains open.
[Linked P-384 dispatch](../proof/client-p384/README.md) · [Native scalar and equation proof](../proof/client-p384/SCALARS.md) · [Client artifact and checks](../experiments/arm64-client/README.md)

The same selected client has a native authorization result from the original connection entry to the first Noise flight routine. Under the stated parsing, PKI, signature, hash and allocator contracts, its sent challenge, received peer key and deployment determine the exact report binding admitted by the policy. It rejects a failed path or signature, a mismatched deployment, and unequal report data. Four read-only loopback tests also observed the unchanged client reject offers before sending a flight. [Client approval path and limits](../proof/client-approval/README.md)

An operator can now bind a reviewed client executable to the EIF and its
PCR policy in a single signed receipt. The offline verifier checks the client
bytes against that receipt using the operator's independently distributed
public key. The candidate still needs a signed pairing and hardware acceptance.
[Paired release procedure](../tee/RELEASE.md#production-build-and-package)

An additional offline command matches a supplied signed release to the original
or framed service ELF, the packed Qwen weights, tokenizer and selected trusted
client. It preserves the application and channel contracts and reports the signed
EIF identity and PCRs. [Match a release to the software proofs](../tee/RELEASE.md#match-the-signed-release-to-the-arm64-application-proofs)

The selected ARM64 client’s OpenSSL provider table binds its SHA-384
initialization and finalization callbacks and its update routine. HOL checks
the callbacks, the FIPS initial state, the updater’s 128-bit bit count and the
finalizer’s 48-byte big-endian output. Both the scalar fallback and ARMv8
hardware compressor compute the FIPS SHA-512 result for one arbitrary block
and chaining state. The public dispatcher returns that result for either value
of the hardware capability bit. The updater’s block counts, copy arguments and remainder
cursor are checked, along with the finalizer’s marker, one- or two-block
decision and zero-fill arguments. The linked musl routines copy every
original byte for lengths up to 128 and zero every destination byte for lengths
up to 112. From the exported `SHA384_Final` entry, a machine theorem connects
the pending suffix and both length words to FIPS padding, one or two actual
compression calls and the 48-byte output. The linked updater now proves the
exact buffered bytes, cursor and bit count when the pending data and the new
chunk fit below 128 bytes. When a pending block fills, it passes the correct
128 bytes to the public compressor. After a bulk call it copies the exact
remainder. For messages of up to 127 bytes, the native initializer, updater and
finalizer share a byte-list context. Initialization establishes it for the
empty message. Every chunk in any partition preserves it for the accumulated
prefix. The finalizer maps that context to the 48 FIPS digest bytes. The bounded theorem permits arbitrary chunking within this range.
[Native SHA-384 proof](../proof/client-sha384/README.md)

For one Update on a fresh context, the linked native routines prove the
SHA-384 digest on both CPU paths. For any input length below 2^64 bytes
under the stated mapped-memory and separation premises, Update hashes the
complete blocks, buffers the remainder and stores the 128-bit bit count.
Final returns the 48 FIPS digest bytes. The Rust attestation adapter uses
one Update. Its full call sequence, provider lookup and allocation, and
arbitrary repeated Update calls still have separate obligations.
[Native single-update digest](../proof/client-sha384/evidence-one-update.json)

The linked SHA-512 dispatcher returns the FIPS chaining state on either
value of the CPU capability bit, for every positive count below 2^57 when
the input spans 128 bytes per block. This includes the scalar fallback and
the final pipelined reads on hardware.
[Public dispatcher replay](../proof/client-sha384/evidence-public-bulk.json) · [Hardware compression replay](../proof/client-sha384/evidence-hardware-bulk.json)

The production attestation hash method returned the expected digest for all
six historical AWS signing inputs on each CPU path. Guest traces tie the Rust
adapter to OpenSSL’s provider selection, SHA-384 callbacks and the selected
ARMv8 or scalar compressor. Seven boundary cases per CPU also passed.
[Native adapter runs](../proof/client-sha384/README.md#production-attestation-hash-adapter)

The Rust adapter's native success continuation copies the 48 returned bytes
into Some. Other representable result lengths through 64 produce None.
The method accessors return the pinned SHA-384 descriptor, and an empty EVP
Update returns success directly. On the initialized provider path, the
stock model proves the native update target, arguments and restored stack
at the indirect branch. A separate, pinned ARM instruction model follows
the actual branch to SHA384_Update. From the selected registration table
and empty callback fields, the linked method constructor initializes the
loop, installs all nine callbacks and reaches the count validation.
Provider lookup by name, allocation and caching remain open.
[Registration and indirect call replay](../proof/client-sha384/evidence-evp-branch.json)
[Rust and EVP replay](../proof/client-sha384/evidence-evp-edges.json)

In 16 executions of the Rust adapter, guest register traces connect the
method allocated by OpenSSL, its nine registered callbacks and the selected
digest state across initialization, update and finalization. Six altered
trace values were rejected. Universal dynamic method selection remains open.
[Provider construction traces](../proof/client-sha384/evidence-provider-trace.json)

The same client sends both its challenge and its ephemeral secret request to
Snow’s Linux RNG. On each successful 32-byte fill, the linked retry loops and
consumer copies preserve exactly the bytes supplied by the OS. Interrupted
reads retry, and incomplete or erroneous fills cannot return a successful
challenge or secret. Entropy quality conditional on public history remains
an OS premise. The two-call counting proof permits the second read schedule
to depend on the revealed challenge. Each admissible challenge/raw ephemeral
pair has one 64-byte OS input. Each admissible challenge/clamped ephemeral
pair has 32. [Linked client RNG proof](../proof/client-entropy/README.md) · [Two-call sampling law](../proof/client-entropy/SAMPLING.md)

## Opt-in static SHA-256 candidate

Three fresh ARM64 Linux/musl builds tied the static SHA-256 service candidate
to the original machine-proof ELF. After stripping, the complete executables
match byte for byte, including the load maps, read-only data and 615,864
executable bytes. A byte match lets the proof reuse its existing code and
data addresses within its stated premises. Operator approval, actual EIF
contents and the trusted-client artifact still need a deployment binding.
[Service build evidence](../experiments/static-sha256/service-profile-evidence.json)

On the candidate ARM64 executable, HOL follows HMAC from entry through both
SHA-256 calls, both wipes and normal return. It proves the two 64-byte pads
and the 32-byte inner digest zero, register and stack restoration, and a
bounded write footprint. The linked input, finalization, compression and libc
proofs discharge the native callee contracts. The theorem requires the actual
code and IV, an initialized receiver and the stated buffer and stack layout.
On the same image the streaming input theorem accounts for every chunk,
including a partial block carried across calls. Finalization proves the actual
32-byte digest written for the represented message, across both padding paths.
The HMAC value proof follows both native hash calls and proves the 32 output
bytes equal Noise’s 32-byte-key HMAC reference. An inhabited RFC 4231 execution
checks the published digest from the linked entry point. The HMAC post-hash
trace and the hash adapter post-copy trace account for every
architectural load until return from their respective frames.
Given an installed private key and a 32-byte peer input, the linked Snow DH
method writes the RFC 7748 result and wipes its temporary. Both roles reject
an all-zero contribution. For a nonzero result, the native handshake key
schedule derives both reference HKDF outputs. The complete transport split
returns the two keys in role-dependent order and clears the old symmetric
state and two temporary buffers. The linked fixed-base provider now discharges
the Noise writer's RFC 7748 call rule on the selected service ELF. The
surrounding endpoint proof must carry the resulting bytes through the actual
transcript and wire transitions. [Native Noise provider](../docs/native-edwards-scalar.md#noise-provider-call)
[Cumulative handshake proof](../experiments/static-sha256/noise-handshake-evidence.json)
The linked curve proofs cover the native ladder arithmetic, field inversion and
canonical output. Raw entry through the last of 255 rounds matches RFC 7748. The
[extended ARM model](../experiments/static-sha256/arm-model/README.md)
discharges the last SIMD selection at the complete curve return. The same
model covers both callers’ all-zero rejection gates and both ChaCha block
routines on a single block. For the Noise handshake’s empty payload and 32-byte transcript,
both complete Snow methods derive the one-time key in native ChaCha20. The
writer returns the RFC 8439 tag. The reader accepts exactly that tag and
preserves the supplied destination on either return. The instruction model, key initialization and remaining call boundaries
are recorded with the [curve and cipher proofs](../experiments/static-sha256/PRIMITIVES.md).

The linked ChaCha20 stream wrapper now has entry-to-return theorems for fresh
and cached keystream. They cover arbitrary supported input lengths and starting
cursors, specify every output byte and the final counter, cache and cursor,
and require the stated memory separation and remaining counter capacity.
In both detached AEAD methods, the native Poly1305 loops absorb every full
16-byte block of associated data and ciphertext. A remainder of 1–15 bytes
produces one zero-padded block. The remaining transport obligation joins
these loops to key setup, the stream cipher, length encoding, tag processing
and the caller’s success and error paths.
[Stream proof and evidence](../experiments/static-sha256/arm-model/STREAM.md) · [Authentication loops and padding](../experiments/static-sha256/AEAD-BLOCKS.md)

For fixed-base public-key derivation, the signed-digit recoding reconstructs
the original scalar and the linked Edwards-to-Montgomery projection writes the
canonical public bytes. The scalar-multiplication loop must still establish
that its output point represents that scalar times the basepoint.
[Fixed-base proof](../docs/native-edwards-setter.md)

[Candidate proof and evidence](../experiments/static-sha256/README.md)

The candidate's linked Dalek wrapper now connects the clamped scalar and
decoded peer residue to the actual multiplication entry path. Each reachable
clamped scalar has exactly 32 seed preimages. The candidate
machine proof covers the ladder and output encoding. Connecting those results
to the computational session theorem remains open. Both native
tracks still need deployment initialization and a measured release binding.
[Noise refinement](../proof/noise-refinement/README.md)

For any fixed public sequence of successful 32-byte NSM fills, the executable fill contract identifies the emitted seeds and discarded final-reply bytes. Each possible raw output tuple has exactly the same number of hardware input tapes. Applying the checked clamp contributes 32 raw choices per seed. Under a jointly uniform hardware byte tape conditional on that public schedule, each ordered clamped tuple has probability `(2^251)^(-q)` for `q` fills. The analysis leaves the device byte law, success/length selection and linkage to releases explicit. [Entropy sampling proof](../proof/entropy-sampling/README.md)

For fixed-base X25519, the source-level counting proof relates these raw device tapes to repeated public encodings. Write `N=2^251` and `c=27742317777372353535851937790883648493`. If the fixed-base encoding identifies exactly the two subgroup signs, there are `N+c+1` colliding ordered pairs of clamped draws out of `N²`. The proof gives the exact two-draw probability and the `choose(q,2)·(N+c+1)/N²` bound across `q≥2` draws, conditional on the joint hardware byte law. HOL Light establishes the quotient for the standard RFC 7748 function and its canonical 32-byte outputs. The remaining premises are the native setter’s agreement with that function and the device distribution. Given an accurate mapping from monitored epochs to the draws that supplied their responder keys, a client key-reuse decision identifies either two epochs enrolled from the same draw or a collision covered by this count. [Public-key collision proof](../proof/public-key-sampling/README.md)

## Framed packet observations

The multi-context Noise game now exposes both handshake frames, application
ciphertexts and a client receipt after successful authenticated decryption.
CryptoVerif proves left/right secrecy and three injective correspondences,
including the receipt's exact ciphertext input and matching responder send.
Verus connects those public encoders to the one-shot request and service paths,
the handshake schedule, and the transcript reconstruction at arbitrary write
cuts. The remaining composition must derive group and primitive instantiations
and the joint distribution of attestation bytes, receipt eligibility, release
lengths and write cuts from the authorized leakage. The exact symbolic bounds
and replay instructions accompany the [packet experiment](../proof/noise-packets/README.md).

The trusted Nitro client now uses a checked COSE/path-to-policy adapter. For
the actual read offer and challenge, an approved application attempt matches
a unique monitored key-owning epoch or exhibits an unissued claim, a collision
between specific digest inputs, or a reused responder key. Receipt attempts
require a completed request write and authenticated, ID-matching response.
For a finite coupling, the weighted single-report distinguishing gap is
bounded by mismatched phase/cut observations and the packet bytes needed
for that cut. Hardware issuance and the joint coupling still require separate
justification. [Attested receipt proof](../proof/attested-receipt/README.md)

For finite adaptive polls of client application-write streams, the checked
simulator obtains each reached lane's phase/cut information once, fetches a
response only on the first visible digest byte, and hashes each distinct
required ciphertext once across lanes. The weighted distinguishing gap and
unauthorized-receipt event are bounded by reached packet mismatches and
monitored issuance, collision and key-reuse events. Repeated polls of a lane
count it once per applicable category. The joint tape distribution, native
leakage and sequential source sampling remain obligations.
[Adaptive receipt experiment](../proof/adaptive-receipt/README.md)

The verified Nitro client and its monitored receipt path now reduce unissued
claims to certified-leaf coverage, signature/digest origin and hardware epoch
provisioning. CryptoVerif bounds raw-message origin for modeled honest leaves.
A finite counting proof gives the duplicate probability bound for independent
uniform 32-byte challenges. Trustworthy hardware issuance, fixed primitive
instantiation, entropy quality and the joint application game remain open.
[Signed report origin](../proof/signed-report/README.md)

The joint attestation monitor extracts the exact certified signature check or
a 159/161-byte SHA-256 collision from an unauthorized receipt. The finite
coupling charges the first packet, hardware, key or game event once per tape
and records unmatched game submissions. CryptoVerif bounds a shared
signing-origin or SHA-256 loss flag. Realizing the modeled game marginal and
the deployment's submitted queries remains an application obligation.
[Computational binding monitor](../proof/binding-monitor/README.md)

The online adapter routes a monitored receipt query using the publicly
reconstructed leaf handles and budgets. A finite product-law proof gives the
same observable marginal for pre-sampled independent coins and the
on-demand attestation oracle. Source-selected query mass is bounded by the
instantiated oracle loss plus unmatched executions. Hardware entropy and
signing records, public-history implementation cost, fixed primitives and
physical packet/leakage distributions remain deployment obligations.
[Online attestation oracle](../proof/online-oracle/README.md)

In the adaptive receipt experiment, the responder-key reuse charge now splits into repeated enrollment and distinct draws yielding the same public key. For a fixed public fill schedule and a conditionally uniform device tape, the distinct-draw contribution to the observer’s distinguishing bound is at most `choose(q,2) × (N+c+1)/N²`. Here `N=2^251`, `2N+c` is the prime subgroup order, and `q` counts successful key draws. Multiple histories sharing one device tape are included in its marginal weight. For public schedules with different draw counts, the bound uses the weighted mean of `q(q−1)/2` when the device marginal is uniform within each schedule. The linked fixed-base provider satisfies the sign quotient on the selected service ELF. Applying the bound to a deployment still requires its enrollment relation and the law of the device bytes conditional on the schedule and public history. [Weighted collision reduction](../proof/public-key-sampling/README.md#impact-on-the-application-distinguishing-bound)

HOL Light counts the pairs for which two executions of the selected native fixed-base provider return the same 32 bytes. There are exactly `(N+c+1) × 32²` such ordered raw seed pairs out of `2^512`. Turning that count into a probability of key reuse in a live session requires the distribution of the deployed draws and the connection from the observed provider outputs to the enrolled keys. [Native return-byte theorem and observation point](../docs/native-edwards-scalar.md#exact-probability-for-observed-return-bytes)

For adaptive tests of the monitored client's writes, the application can now use the public Noise channel bound once. The checked reduction charges each side separately for a phase or write-length discrepancy and for the difference between the source trace and the implemented channel driver as seen by the same public test. A deployment must supply an efficient driver, qualify its auxiliary input and costs, and bound those discrepancies and the primitive advantages. [Concrete receipt-channel bound](../proof/noise-packets/RECEIPT-HYBRID.md)

For the adaptive setup loop, the public context reply and its accepted acknowledgement determine the exact authorization query before the issuer gives its answer. The proof tracks all reached calls across contexts. If the ideal and source normalized issuance histories differ, there is a reached query where their feedback differs in the evolving state. The ideal provider still needs the measured joint law for denials, missing documents, malformed replies and the exact evidence carried by a formed offer. [Adaptive issuer refinement](../proof/application-issuance-refinement/README.md)

On an ordinary worker return in both selected service binaries, the native session resets the decoder and drops its workspace before attempting to close the same accepted stream used for the receipt. The trace proof preserves the public observer’s stopping decisions. A close attempt alone cannot establish when the peer has drained queued bytes, observed EOF, or when the platform has disposed of memory. [Worker teardown and observations](../proof/application-lifetime-refinement/README.md)

Both service images start with cancellation clear. The worker fork preserves the inherited cancellation state. If cancellation is pending and enabled at the connected close, the worker can reach thread exit before requesting the close. Under the checked sole-thread conditions it requests process status zero. A zero status therefore leaves receipt completion and peer EOF unresolved. Reachability of the pending state and platform disposal require further evidence. [Worker cancellation and stopped observations](../proof/worker-cancellation/README.md)

The common simulator can initialize its original full-byte observer from a single uniformly sampled 128-bit integer. Every positive u32 table mass admits every draw. For table mass T and N = 2¹²⁸, let j = N mod T. The additional probability error for each public test is at most j(T − j)/(TN), strictly below 2⁻⁹⁸. Each arm retains its existing issuer, schedule, payload and packet terms. The simulator still requires a single calibrated public table and an independent draw. [Total public rank](../proof/total-public-rank/README.md)

## How the proof results fit the selected release

The development-signed reference check exercises `original` and `framed` separately. Each profile selects a specific service, the same ARM64 client, model, tokenizer and boot files, and the proof data for those artifacts. Within each profile the security experiment compares two hidden game choices. The archived relay also pairs an original service with a framed service on different connections. Those connection identities stay visible in the native observation used below. [Full-size qualification record](evidence/reference-release-profiles.json) · [Release identities and hardware evidence](RELEASE-EVIDENCE.md)

| Result | What the next proof can use | What remains to establish |
| --- | --- | --- |
| Public simulator and native execution | The original V1 runner supports a stopped m-of-q header test over adaptively reached private draws. At certified forks it bounds ideal successes by the fair binomial tail plus first-escape probability, capped at one. The returned-prefix observer refines the writer cut before checkpoint installation. It credits the addressed bytes already returned and can distinguish an issued call from the return that changes the visible prefix. [Repeated stopped header test](../proof/repeated-header-deadline/README.md) · [Public and private evidence before install](../proof/returned-prefix-observer/README.md) | Applying the test requires a genuine causal observer, conditionally fair draws and evidence of real successes and first escapes under the same experiment. A pending raw write proves no new byte. The fixed public reference prompt determines its 47-byte request. The measured TCP archive provides no general pre-header length for hidden alternatives. Elapsed time, arbitrary host queries and an efficient simulator for the whole V1 observation remain open. [Native allocation and delivery conditions](../proof/public-allocation-header/README.md) · [Causal availability of private lengths](../proof/request-header-source-view/README.md) |
| Fresh attestation and the responder | A public environment can stop on the first stock offer verdict. One joint signing experiment caps candidate approvals by counting approvals outside the earlier signing inventory and different challenges landing on the same signed entry. A separately established real approval floor above that cap supplies a distinguishing gap for the stated generator class. [One-game approval ceiling](../proof/joint-approval-game/README.md) · [Contact and continuing service](../proof/fixed-route-approval-frontier/README.md) | The class requires the same public prior, authenticated signing inventory, honest challenge law and comparable verifier semantics. The illustrative 7/50 gap uses assigned parameters. Actual approval, issuer access, authority to continue the responder in both worlds and signing-game costs still need evidence. The approval and request-header tests are distinct admissible environments. A guarantee for all environments must satisfy each applicable lower bound. [Issuer and responder setup](../proof/ideal-responder-origin/README.md) · [Counting and coverage assumptions](../proof/joint-approval-game/README.md) |
| Cryptography in the selected client | For the archived ARM64 client `4c470499`, the stopped-entropy receipt can link a primary-source outcome or a returned Noise key to the same reached ticket that produced the application observation. In the two-profile example, a stopped source refusal or a differing returned key adds three tickets beyond the earlier model and execution discrepancies. Unreached entropy calls incur no first-cause charge. [Source outcomes on application tickets](../proof/stopped-entropy-application/README.md) · [Conditional source and key hazards](../proof/entropy-key-hazards/README.md) | A release-specific cryptographic estimate still needs authentic conditional source and key laws, hardware and OS behavior, correlations with stopped application states, and an admissible public simulator schedule. The recorded key comparisons and compiled native seed routes establish local identities and behavior of those fixtures. [Native seed collection](../proof/client-ctr-device-fallback/README.md) · [Conditional sampling law](../proof/entropy-key-hazards/README.md) |
| Resource counts and the security bound | The weighted comparison preserves each original packet cell, each model-to-participant link, the final endpoint marginal and every entropy ticket. It charges one first applicable discrepancy per eligible ticket. In the worked 48-ticket law, eleven tickets are charged, the device has 39 accepting tickets and the final acceptance count lies between 31 and 39. [Disjoint charges on the full law](../proof/stopped-entropy-application/README.md) · [Underlying application and packet association](../proof/joint-workload-refinement/README.md) | With the example’s hypothetical primitive prices the inherited ordinary cost is 21 tickets, giving a fair-guess ceiling of 5/6. Without these prices the whole bound stays unset. The same observer, causal correspondence, true stopped laws, primitive bounds and runtime costs are needed for a deployment. [Original counter and cost qualifications](../proof/release-workload-estimate/README.md) · [Population and pricing assumptions](../proof/stopped-entropy-application/README.md) |
| Cancellation and disposal | On the selected kernel, a stopped worker’s local translation acknowledgment can be justified by the owning CPU completing the armed invalidation for the same rollover, through its final instruction barrier. Both measured service profiles use the same kernel and process-specific teardown cuts. An interruption after the bit clears can still leave the translation outstanding. [Which CPU completion counts](../proof/completed-cpu-epoch-invalidation/README.md) · [Worker stop and custody](../proof/stopped-enclave-epoch-custody/README.md) | Actual reuse requires the complete eligible CPU and copy-generation inventories, stable unpublication, architectural execution evidence and separate acknowledgments for devices and outstanding transfers. The V1 target permits protected retention. The local CPU result supplies neither a platform disposal observation nor a progress guarantee. [Revocation and stale translations](../proof/retired-frame-translations/README.md) · [Generation and ownership requirements](../proof/interleaved-epoch-custody/README.md) |

The source finishes its four-byte header before offering any ciphertext payload. At each reached private-length fork, M possible authorized releases allow at most min(8,192, 256M) matches through byte three and min(8,192, M) through byte four. Before the first request send, the selected client’s completed prefix store at A and nonempty prompt’s last copy store at address T with width W give the exact length T + W − A + 25. The separate empty branch gives 33. For a fixed page-aligned prefix address independent of L, the best match counts for the first three bytes and the full header out of 8,192 are 727 and 3 with page addresses, 7,479 and 129 with 64-byte cache-line addresses, and 8,192 and 8,192 with exact byte addresses. These counts use the two store start locations and the terminal instruction site and width. This signal helps the simulator at the checkpoint only if the authorized provider delivers the addressed client events in time and the simulator publishes the corresponding bytes. A relay’s socket view alone supplies no such earlier event. Receipt completion is a separate condition on the same run. [Encoder stores](../proof/native-encoder-access/README.md) · [Early header and private receipt](../proof/stopped-private-receipt-header/README.md) · [Observation resolution](../proof/encoder-header-resolution/README.md)

For this packet example the guarded ideal subtotal is 5667 / 2²⁵⁵ + 24 / 2¹²⁸ + 156336 / 2¹⁰⁶ under the packet’s exponent and hash-carrier laws. Using the provider ceiling for successfully processed inputs changes the last numerator to 4123168603792. A separate random-compression calculation with no prior queries and two maximum-length FIPS messages per tester gives a weighted subtotal at most 6.278 × 10⁻⁴³ for the fourteen collision terms. Its bound counts all distinct prior queries, including preprocessing, when those exist. The deployed fixed SHA-256 function still needs its own valuation. [Metered packet](../proof/packet-resource-frontier/README.md) · [Random and fixed compression](../proof/packet-hash-collision/README.md)

For the illustrative packet target of 2⁻⁸⁰, the guarded ideal subtotal of approximately 1.9270 × 10⁻²⁷ leaves a budget R ≈ 8.2525 × 10⁻²⁵. The original PRF-ODH term gives a common sufficient allowance R / 168. The DH-Extract reduction gives R / 228 across weights 82, 46, 28, 12 and 60. Applying either budget requires justified, separately timed primitive bounds and the complete arm-specific refusal rates. [Resource vector](../proof/packet-resource-frontier/README.md) · [Original workload](../proof/release-workload-estimate/README.md)

The joined approval-rate theorem bounds the weight of ideal trials with a retained current responder witness in the same population as the public approval test. Let `K` be the required online weight after accounting for archive hits and exceptions. Each trial may supply a corresponding protected run. If the earlier returns precede the run and its log and cutoff match, the proof counts a retained current witness whenever one exists, including when an earlier return also matches. Suppose at most `U` credited weight is unmatched, `B` is covered only by an earlier return and `S` is covered by a stopped current run. At least `max(0, K − U − B − S)` then has a retained current witness. The deployment must justify those allowances, its real approval probability and correspondence to the actual peer. The ordinary relay forwards bytes to an operator-supplied enclave. The measured service asks its NSM for evidence bound to the challenge and its generated responder key. V1’s s budget counts signature verifications. An authenticated operator capture can establish one accepting execution. A positive construction still needs an authorized issuer path or sufficient alternative coverage under the common setup. A universal exclusion needs a real lower bound and upper bounds covering every permitted simulator that leave a gap above the proposed ε. [Weighted responder theorem](../proof/fresh-responder-tickets/README.md) · [Client approval threshold](../proof/fresh-issuer-coverage/README.md) · [Ideal interface](security-experiment.md#ideal-service-interface) · [Measured issuance](../proof/nsm-issuer/README.md)

## Remaining proof obligations

For the padded candidate, an enrolled session can supply addressed reads from
the request and response buffers retained after its Noise handshake. The lane
proof relates each returned fragment to the selected worker under the stated
key, seal and selection premises. A local replay accepted two separate sessions
and matched each client receipt to its own response ciphertext. The release
proof still needs to establish which native worker and stream supply each
scheduled read and with what probability.
[Retained-session proof](../proof/padded-session-port/README.md) ·
[Native replay](../proof/padded-session-port/native-evidence.json)

The source simulator can now allocate the logical socket at issuance and keep
its offer, both flights, request, response and receipt in the same entry.
A refused launch still occupies its ordinal. Later launches and reads on
other sockets preserve the entry. An eligible receipt uses the digest of its
own response. The release still needs the association between these ordinals
and physical descriptors, including at pending calls and stops.
[Enrollment and receipt routing](../proof/padded-session-enrollment/README.md)

The measured ARM64 CLI uses the same TCP object for the handshake and
application request. Its linked response reader and receipt writer load the
descriptor selected by the connector, assuming ordinary call and live-storage
contracts. Two concurrent QEMU clients matched their own loopback socket
inodes through challenge and EOF. Mapping the open file description through
the relay to the enrolled enclave epoch remains a deployment obligation.
[Client socket binding](../proof/padded-client-socket-binding/README.md)

On the guest side, the padded ARM64 worker passes its accepted VSOCK descriptor
to the protocol and stores the same descriptor for cancellation polling. The
intervening close takes the listener. This holds at the protocol call under
the linked helpers’ ordinary return and memory contracts.
[Service socket binding](../proof/padded-service-socket-binding/README.md)

V2 permits adversarial relay routing. Among completed service records, a
unique full-handshake match identifies the issuer if its record is present
and agrees with the client. Two matching service entries require reuse of
a provisioned key draw or a collision between distinct returned public keys,
given the actual draw-to-entry mapping. This bounds ambiguity separately
from missing origins and authentication failures. All six development relay
journals had distinct responder keys. [Completed handshake attribution](../proof/padded-socket-attribution/README.md)

For a returned startup whose outgoing and incoming stream prefixes supply the
established client's handshake in both directions, the padded source proves
that the service generated the matching second flight. With a common digest
interpretation the client and service agree on the deployment, key, binding,
and issued offer. The service may return failure after all second-flight bytes
were written. This case requires no completed service entry. At a pending
frame I/O call the same conclusion holds under ordered operand-prefix
progress. The client's completed read requires all 48 reply payload bytes.
In the selected ARM64 writer a successful final send leads directly to return.
Adversarial insertion or rerouting, native live-call attribution, and timing
remain deployment obligations. [Pending calls and ARM64 writer](../proof/padded-socket-attribution/README.md#client-establishment-during-an-outstanding-operation)
[Issuance and stream-prefix theorem](../proof/padded-socket-attribution/issuance.rs)

On the active-network length-dummy game, CryptoVerif proves that an initiator
accepting the second flight has an earlier matching responder preparation.
The injective query includes the same replicated context, both flights,
the static key, prologue and both directional keys, and precedes any application operation. Under a faithful
association with the padded source, agreeing on the nonce and deployment
then follows unless the reached binding or deployment preimages collide.
Distinct evidence documents can carry the same bound claims. The game
allowance and the release-to-game association remain separate obligations.
[Active handshake origin and computational bound](../proof/padded-handshake-origin/README.md)

In the stateful V2 game, each acceptance also has a distinct successful
issuance with matching cursors, challenge, offer, key and binding. The
constructor supplies the challenge and offer to the modeled role. Identifying
the bytes a native client actually read requires the release-to-game proof.
[Stateful issuer correspondence](../proof/padded-handshake-origin/README.md#stateful-v2-issuer)

On the selected ARM64 client, the offer decoder consumes the populated
TCP read buffer with its original length. When the envelope parser is
reached, its input is exactly that buffer's suffix starting at byte 176,
under the Linux read and live-storage assumptions. Proving which issuer
produced those bytes still requires the signing and session histories.
[Socket-to-parser proof](../proof/padded-client-socket-binding/README.md#from-the-socket-to-the-attestation-parser)

For the padded source approval witness, the monitored-root signing theorem
identifies a break in the certificate history or an earlier signing of the
report message under the leaf key. Every matching report issuance carries
the exact protected bytes and signed payload parsed from the received
envelope. Another signing oracle with that key can also account for the
message. Associating a row with a physical responder requires a faithful
issuer history, including repeated signings.
[Received report signing history](../proof/padded-packaged-offer/README.md#signing-history-of-the-received-report)

The signed payload has one unambiguous module identifier under the production
document grammar. An observer recovered it from each of three reverified
historical development sessions and matched the Nitro launch record in all
three cases. Each of the six crossed comparisons failed. In a subsequent padded x86 run, the client accepted a fresh offer from the measured development image. Offline verification tied its signed module identifier to the launch and rejected a changed challenge. In the measured worker, responder construction dominates the unique evidence call in the reached start invocation. The run uses a same-parent observer and supplies one successful history. A deployment-wide bound still requires an authenticated release selection and the laws for other possible histories. [Padded x86 replay](../proof/padded-x86-nitro/session-evidence.json) [Measured worker](../proof/padded-x86-nitro/worker-evidence.json)
[Module identifier and launch comparison](../proof/padded-packaged-offer/README.md#mapping-a-signed-report-to-a-nitro-launch)

The measured x86 service's successful start passes the challenge from its read buffer and the responder's public key into the 161-byte binding preimage. The evidence path passes the resulting 32-byte digest intact to the NSM driver. The three linked preimage serializers agree with the expected padded encodings for arbitrary field bytes at the checked ABI layout. This establishes the caller's operand correspondence under the stated hash, ABI and callee contracts. On this measured x86 build, the linked driver serializes all 32 binding bytes into the 77-byte ioctl request. For a successful canonical response with a 4,493-byte document, the provider returns the original document bytes and the driver clears its raw response buffer before deallocation under the checked allocator and ABI conditions. Hardware issuance, other response shapes and the distribution of failed and interrupted sessions remain separate obligations. [Driver and document return](../proof/padded-x86-nitro/README.md#nsm-request-and-document-return-in-the-x86-executable) [Measured operand correspondence](../proof/padded-x86-nitro/README.md#from-the-received-challenge-to-the-nsm-driver)

The measured x86 ioctl failure path now covers all 4,095 Linux errno returns. Both error classes poison the reached provider and return through an absent offer. The linked service caller exits before its offer write under the checked cleanup contracts. A Verus comparison over addressed handles permits intervening grants, pending polls on one handle, and returns on another. On a common device tape it preserves the stopped issuer journal for every finite history-dependent controller. Relating the tape, enrollment and schedule to both deployed experiments remains open. [Failure paths and addressed schedule](../proof/padded-x86-nitro/README.md#failed-ioctl-and-interrupted-issuer-schedules)

The timed issuer comparison now allows the two executions to have distinct completion times, results and public resource samples. For any finite weighted pairing of supported issuer runs, the weight of the first reached public difference bounds any common controller's acceptance gap. A second bound uses possible differences at reached deadlines when the return times are known only within brackets. In the padded x86 run the parent clock brackets the attestation return within 921,200,281 ns under the observed route. Instantiating the full application bound still requires the release marginals and their joint observations across setup, application processing and cleanup. [Timed issuer proof and hardware bracket](../proof/padded-x86-nitro/README.md#issuer-polls-at-public-deadlines)

A combined theorem feeds the stopped timed issuer history into a public choice to stop or enter the existing raw application comparison. A matched handoff requires an issued document, its matching framed offer and both complete addressed flights. Early stops retain their votes and incur zero application charge. A matched continuation keeps its conditional primitive price and both stopped-cut costs. The finite mixture charges unenrolled or issuer-divergent rows at most once. Instantiation still requires the deployed enrollment law, transport-state correspondence and conditional application marginals. [Timed-to-application theorem](../proof/padded-x86-nitro/README.md#from-timed-issuance-to-the-raw-application-comparison)

For the retained ARM64 client, the certificate path saves its supplied whole
second and uses the stock client's inclusive validity checks at the first CA,
each reached intermediate CA and the signing leaf. The transferred time-error
block returns reason 4. This applies to valid parsed profiles and the time
argument at path entry. The measured caller now carries a successful normalized
realtime sample through the inclusive freshness window and passes its whole
second to those certificate checks. Clock truth, the signed provenance of the
parsed fields and the release clock distribution remain assumptions or open
obligations. [Clock and freshness proof](../proof/padded-client-clock/README.md)
[Certificate date checks](../proof/padded-client-certificate-time/README.md)

For the fixed-cap candidate, three obligations remain before the honest-session bound applies to the deployed application.

1. Establish the deployed entropy and provider laws, including conditional draws after failures and restarts. For a successful matched pair, the two native Noise finish operations derive the sampled row’s directional keys from the original public-key and DH computations. The row retains the weight of the three raw seed tickets. Applying this result across sessions requires the joint draw law and the actual refused and partial handshakes. [Native key derivation and row weights](../proof/padded-native-row-keys/README.md) · [Honest-session premises](../proof/padded-odh-traffic/README.md)
2. Bind the release's real and ideal stopped histories to the addressed application driver. For a finite independent honest roster, it now runs private submissions, packet sends, corrupt callbacks, outstanding reads and private returns in scheduler order. The application bound charges the first differing history on each successful retry tape and retains disagreements after exhaustion. Establish which deployed transitions agree, including the ordering of handshake events. [Interleaved application and retry bound](../proof/padded-interleaved-application/README.md) · [Adaptive packet scheduling](../proof/padded-interleaved-roster/README.md)
3. Relate the ARM64 executables' observable stops, timing and resource use to those laws. The cancellation checker follows the worker’s Linux poll on a retained unsigned successor. A fresh checkout can restore and validate those exact bytes. The historical service with digest beginning `0fb8a980` is also available. Its linked callback passed 24 emulated ARM64 socket-pair checks. Both inlined generator calls use the captured descriptor and branch on the returned result and mask. [Inline poll decisions](../proof/padded-cancellation-observer/selected-inline.json) [Original-service results](../proof/padded-cancellation-observer/selected-guest.json) Supply numerical bounds for each primitive at the cost of the complete tester, then bind the approved artifacts to a witnessed Nitro run. [Retained successor and native replay](../proof/padded-cancellation-successor/README.md) · [Primitive work](../proof/padded-packet-work/README.md) · [Release procedure](../tee/RELEASE.md)

One controller now makes its send decisions from prior authorized observations across all active setup and retry tapes. The resource keeps successfully provisioned workers up to first exhaustion. The bound charges the full weight of exhausted tapes and the first differing public decision on successful tapes. The dynamic-registration proof also carries the reached recipient map, private deliveries and pre-session choices through a complete retry population. Connecting that rich execution to the same public controller, including what a host sees before requesting a read, still needs an operational correspondence. [Single public controller](../proof/padded-all-tape-controller/README.md) · [Dynamic registration on full tapes](../proof/padded-dynamic-retry/README.md) · [One-byte request test](../proof/padded-request-presence-test/README.md)

The six obligations below share inputs and can advance in parallel.

- **Release and attestation (1–2).** An operator can identify the signed client, service, policy, model and EIF while the attestation proof specifies what the ideal issuer may sign. These meet when the release measurements and a fresh challenge identify an authorized responder and epoch. [Release validation](../tee/RELEASE.md) · [Ideal attestation](../proof/ideal-attestation/README.md)
- **Native code and cryptography (3).** The client signature verifier, service attestation error paths and worker cleanup can each be proved against pinned executables. Reusing a result for the selected release requires a matching artifact digest and its stated preconditions. [Client signature verifier](../proof/client-p384-context-pool/README.md) · [Service issuer errors](../proof/nsm-failed-issuance/README.md) · [Worker cleanup](../proof/retired-decoder-boundary/README.md)
- **Scheduling and observations (4–5).** The scheduler proof can start with addressed game calls, returns and their costs. Independently, native proofs can determine which bytes, instruction addresses and completion events are observable at each prefix, including an incomplete read. Their joint obligation is one feasible simulator reproducing the allowed observations together under the same choices of the host and the same resource budget. [Queued authentication verdict](../proof/queued-authentication-verdict/README.md) · [Observation boundary](security-experiment.md#exact-observation-boundary)

For the variable-length V2 reference protocol’s initial response header, a one- or two-byte read has a known value on every successful delivery. A three-byte read also has a known value when every permitted ciphertext length falls in one 256-byte interval. The stopped-sample theorem reduces the comparison for these reads to the probability that the addressed read completes in each execution. For a longer read that distinguishes two allowed lengths, the separate private-choice theorem bounds how often a strategy can match the chosen prefix given the information it already holds. Applying either result requires the actual delivery histories, including stops, under the release’s observation rule. [V2 response header and outstanding premises](security-experiment-v2.md#charging-a-response-deadline-in-the-full-v2-game) · [Checked prefix and probability theorems](../proof/response-header-choice/choice.rs)

For the selected model, the tokenizer and handler now provide a response-body ceiling of 144 bytes per allowed token. In a run with a one-token limit fixed in advance, a zero-byte size decision reproduces the first three header bytes whenever the addressed response is published. The full four-byte header has a unique match among at most 93 public length choices in this one-token case. For each genuine result already held by the service, the proof counts exactly how many 16-bit policy words select its length. An addressed four-byte test under the uniform policy accepts a nominated length on at most 705 of 65,536 words at the stock cap, including schedules that withhold results. The checked private read, send, transport steps and selected producer now tie that header to its originating CLI request and recipient. On the private delivery path, the recipient receives the genuine produced record after its response receipt flushes. A fixed, publicly supplied one-token histogram now gives an executable policy. With an independent uniform 16-bit word it approximates every body-rank event within 46/65,536 at the stock cap. For one fixed socket, any test of the returned four bytes or empty bytes adds at most the larger arm-specific nonpublication probability to that rank error under the stipulated populations. Across response calls, matching returned prefixes and deducting differences in read address, width and private delivery on those same pairs yields a bound on stopped tests of the complete response rows. Applying it requires conditional counts at every still-matched history. An alternative public rule covers every stock request through 256 tokens. Its first two returned header bytes have a test gap determined entirely by publication rates. For the full header, at the widest stock interval some lengths match on only one of 65,536 possible words. For the six-byte response measured locally, exactly two words can return its full header. Applying that bound to a deployment requires the frequency with which the source returns the same header there. A fixed policy can now drive both applications from their own earlier addressed reads. In the local two-socket replay, the recorded transfer completing the first header differed even though both policy-selected reads and both delivered private records agreed. The mixed dispatcher now retains intervening response and receipt transfers, acknowledgments and addressed private polls in the same history. Its certified transitions can determine an original game trial’s vote through the environment’s stop. For a common comparison transition function and a finite horizon, preloading sixteen independent fair bits per possible round and supplying words on demand give the same accepting weight for every full-history test. The executable comparison draws a word only after a submission is selected. The two-arm proof gives upper and lower bounds on the difference in acceptance using the unresolved weight in each arm. A recorded source return now identifies the raw responder exchange that supplied its four-byte header. Under a fixed source transition function, the same call covers every artificial sizing word at that setup. The deployment’s entropy and failure law still needs evidence. Applying this to the full claim requires the operational transition populations and their weights, bounds on ordinary successful responses, and a single strategy covering timing and the other admitted host actions. [Response budget and application proof](security-experiment-v2.md#charging-a-response-deadline-in-the-full-v2-game)

A fixed two-token test now starts a fresh client session and checks the actual four-byte public return on socket zero. With the stock 256-token sizing rule and an independent fair word, the comparison can select one of the test’s 289 ciphertext lengths on at most 578 of 65,536 words. A local x86 Nitro service produced an accepting return for the emulated ARM64 client. In a subsequent campaign with three launch slots fixed in advance, all three fresh starts returned an accepted header and a verified receipt. An application-wide bound still needs the probability of reaching and publishing that return across the release’s initial states and failures. [Source driver](../proof/response-token-budget/fresh_publication.rs) · [Comparison bound](../proof/response-token-budget/stock_range.rs) · [Development campaign and replay](../proof/v2-arm64/README.md)

The fresh-session driver now proves that a seat receiving its first authenticated grant is ready to attempt a response. For a finite workload, the batch proof keeps every setup weight and identifies the accepting weight with actual published returns. One specified four-case workload has exactly one accepting setup. Its lower bound on the acceptance gap is approximately 24.56 percentage points when the comparison uses the specified two-case gate and faithfully implements the stock rule. The enrolled software provider now binds the ciphertext of a dispatched response to the pair used for the original handshake and request. The release still needs its workload and failure weights, the corresponding deployed responder and a strategy covering all admitted observers. [Four-case comparison](../proof/response-token-budget/four_setup_law.rs) · [Enrolled provider](../proof/response-token-budget/provider_publication.rs). [First-grant verification](../proof/response-token-budget/grant-ready-evidence.json) · [Finite workload bound](../proof/response-token-budget/fresh_mass.rs)

For an accepted ARM64 EIF v4 file, the release reader now has a checked correspondence between the bytes it reads and the complete inputs to SHA-256, CRC32 and PCR0–2, including reads made while checking embedded files. The same result applies to either service profile. Selection of the operator’s file and evidence of its execution on Nitro remain deployment obligations. [Measurement proof](../proof/eif-measurement-stream/README.md)

An optional check compares the measured kernel, command line, executable bootstrap init and NSM module against the recorded Nitro CLI ARM64 blobs in the same signed EIF as the selected service and model. Kernel execution, device authorization and the observed end of the enclave epoch still require deployment evidence. [Reference bootstrap identity](../proof/eif-bootstrap-identity/README.md)

**Final composition (6)** uses the same artifact identities, attestation setup, observation rule and budgets across those results. A fresh hardware session checks the selected deployment. The security bound must still cover all admitted executions, including prefixes that stop. [Target statement](security-experiment.md#target-statement-and-remaining-construction)

| Obligation | Completion criterion |
| --- | --- |
| **1. Identify the deployed release** | For the first V2 profile, bind the selected native x86 client, service, model, policy and EIF to the independently trusted operator's signature and the witnessed PCR0–2. Record how the client receives its approved policy. A different build requires the affected native proofs. The original and framed ARM64 profiles retain their own release verifier. [Selected V2 profile](../proof/padded-admitted-dialogue/README.md) · [ARM64 release verifier](../tee/RELEASE.md#match-the-signed-release-to-the-arm64-application-proofs) |
| **2. Instantiate the ideal attestation capability** | V2 gives both experiments the same measured responder restricted to the original epoch, deployment, challenge and key. Connect the abstract resource and its joint issuance and failure law to the selected platform. [V2 setup](security-experiment-v2.md#shared-setup-and-allowed-operations) · [Archive-only acceptance bound](../proof/ideal-attestation/README.md) |
| **3. Close the native and cryptographic premises** | For that exact artifact tuple, discharge the remaining reachable native call, ABI, aliasing, buffer, dispatch and cryptographic contracts, including the client certificate/P-384 path. Connect the actual entropy draws, scalar/group encodings, fixed SHA-256/KDF, AEAD and signature operations to the precise primitive games and their resource bounds. Both release profiles select the [native client request seal](../proof/model-decoder/client_request_seal.md) and [nonempty application response open](../proof/model-decoder/client_response_open.md). The [client](../proof/model-decoder/client_transport_handoff.md) and [responder](../proof/model-decoder/service_transport_handoff.md) handoffs bind the live per-session keys and sockets. On both candidate services the [first-flight tag verdict](../proof/model-decoder/first_flight_verdict.md) now links the received tag to the worker’s rejection or eligibility to generate a reply. The [four-bit public projector](../proof/public-key-sampling/PROVIDER-LADDER.md) now matches the cofactor class on the main curve and twist at the field-operation level. [Public class theorem](../proof/public-key-sampling/PUBLIC-CLASS.md) |
| **4. Complete the application simulator** | Use one feasible driver for both arms across arbitrary interleavings. The [first-flight stream proof](../proof/noise-packets/FIRST-FLIGHT-STREAM.md) places local client publication before its first write and responder classification at complete-frame dispatch on both candidate service images. The [first-flight scheduler](../proof/noise-packets/FLIGHT-SESSIONS.md) owns the resulting reads, writes and game history for arbitrary interleavings. The [application scheduler](../proof/noise-packets/APPLICATION-SCHEDULER.md) carries those same endpoints through the second flight, encrypted request and response, and ciphertext receipt with exact addressed game inputs and framed outputs. Every recorded application call now retains its [originally enrolled address](../proof/noise-packets/application_identity.md) across later interleavings. The actual five application ports obey the [cumulative per-run budget](../proof/noise-packets/application_call_budget.md). Both release profiles select the pinned client's [native second-flight ingress](../proof/model-decoder/second_flight_ingress.md). The [protected responder](../proof/noise-packets/response_authority.md) derives its authorized send from its authenticated request and handler's completion. The [enrolled conversation](../proof/noise-packets/protected_conversation.md) binds the service and client to one scheduler and gates private delivery on the local receipt flush. Its [receipt-work proof](../proof/noise-packets/protected_receipt_work.md) ties service hashes to the authorized send. A [registered external continuation](../proof/noise-packets/external_continuation.md) handles a class miss with an issued grant. The [resident admission proof](../proof/noise-packets/resident_admission.md) matches both public flights to the addressed scheduler events and moves the paired source endpoints into the private owner. The [shared private collection](../proof/noise-packets/shared_conversations.md) now runs multiple admitted pairs in one scheduler. Every row switch preserves the other rows, buffered wire state and recorded response origins. The [unregistered responder](../proof/noise-packets/public_external.md) computes a wire reply using public weights after an actual game key release. Its [online poll interface](../proof/noise-packets/scheduled_external.md) consumes authorized decisions in their issued order. The [private ports](../proof/noise-packets/private_ports.md) bind each admitted client’s submission and private delivery to its original row and scheduler instance. The shared registry now binds the source client’s request and private result to its admitted grant and selected checkpoint. Specialize that registrar to the deployed clients and connect external clients to their ideal operations. The executable packet scheduler bounds the legal queries of the adaptive environment. Show that the source and ideal registrations correspond to the deployed workers, that each poll sees only the return already available for that worker and ordinal, and that the deployed path withholds on a missing return. At each header commitment, establish the public context, the eligible total and enough covered byte counts to obtain a useful upper bound. Bound the other public differences and one-sided withholding or other private discrepancies under those same schedules. Instantiate the oracle, feedback and coin laws on both arms under every admitted schedule. Instantiate either the [bound on surviving handoffs](../proof/ideal-attestation/conditioned_packet_application.md) with their conditional challenger laws or the [full-prefix game bound](../proof/ideal-attestation/unconditioned_packet_application.md) with one feasible joint bootstrap. For an initial packet context, the [reached-state theorem](../proof/ideal-attestation/reached_packet_application.md) runs the verified setup and resumes its actual scheduler. For a bounded sequential policy, the [multi-context theorem](../proof/ideal-attestation/sequential_packet_application.md) also covers policy stops, terminal attempts and traffic on an earlier ready context. Supply the measured setup laws and their [local transition couplings](../proof/ideal-attestation/setup_population.md), the [checked query ceilings and runtime estimates](../proof/noise-packets/sequential_packet_calculator.md), and a genuine common key origin. These bounds account for the protected-prefix discrepancy and the [two application-arm costs](../proof/ideal-attestation/joint_header_callback_bound.md). Include the adversary’s own operations, signature and collision losses, and simulation time. [Registered checkpoint](../proof/noise-packets/registered_checkpoint.md) · [Adaptive packet driver](../proof/ideal-attestation/packet_environment.md) · [Joint environment game](../proof/ideal-attestation/JOINT-GAME.md). [Composition theorem](../proof/ideal-attestation/CONTINUATION.md) · [Client wire](../proof/ideal-attestation/CLIENT-WIRE.md) · [Registered submissions](../proof/ideal-attestation/OWNED-SUBMISSION.md) |
| **5. Close observable effects and lifetime** | Establish the joint native law of emitted bytes, timing, access, resources, blocking, partial writes, cancellation, failures and private completion. Cover all reachable output sinks, allocator and kernel boundaries, and abnormal termination. Track protected memory until safe disposal, including the identified 8,168-byte retired decoder stack interval. Validate the trusted guest lifecycle, entropy and disposal assumptions on the deployed platform. [Normative leakage](security-experiment.md) · [Native lifetime](../proof/model-decoder/GENERATION-RESULT.md) |
| **6. Qualify and compose the final result** | Run the applicable clean software and native checks for the final artifact identities. Obtain a real fresh challenge, approved-client encrypted request and response, evidence of hardening, and platform lifecycle observations. Bind the signed release and assumption ledger to the end-to-end theorem and its derived advantage bound for every admitted environment. State precisely the remaining hardware, OS, mathematical and proof-system assumptions. [Nitro acceptance](../tee/nitro/LIFECYCLE.md#validation-and-acceptance) |

Both service profiles use the same ARM64 signature verifier. Its linked code imports each 48-byte scalar and digest as an unsigned big-endian integer, reports the 384-bit group order, and reduces a nonnegative affine x-coordinate modulo that order before the final comparison. On successful setup, exactly OpenSSL status 1 reaches the next offer policy check. The original AWS fixture exercised the decoder, certificate path, serializer, hash and signature in one native process at its historical time. The remaining native obligations and the results for the signed certificate chain are recorded below. [Signing input and replay](../proof/client-cose-signature/README.md) · [Integer import](../proof/client-p384-import/README.md) · [Order width](../proof/client-p384-order/README.md) · [Coordinate reduction](../proof/client-p384-remainder/README.md) · [Native decision](../proof/client-p384-verdict/README.md)

For each certificate link, the native checker follows the parent’s point and the child’s signed DER bytes into the P-384 verifier. The source theorem retains those links through the exact leaf and COSE input for the same accepted offer. A debugger confirmed all four historical certificate links on both CPU profiles. The Rust hash proof reaches the native SHA-384 init, update and final calls under the stated provider-lookup and ABI contracts. [Certificate links](../proof/client-certificate-links/README.md) · [Rust and EVP hash path](../proof/client-sha384-rust-evp/README.md)

For one approved offer, the signed bytes of each child certificate determine the public key used at the next verification. Starting with a monitored root, the chain proof either accounts for every certificate and the final COSE input in the signing history before the decision, or identifies the first missing message under a monitored key or the first recorded delegation to an unmonitored key. A missing message separates an unqueried digest from two distinct inputs under that key with equal SHA-384 digests. The result spans all admitted chain lengths and retains the same challenge, responder key, deployment binding and verification second. Applying it requires a faithful signing history, key enrollment and the signature and hash assumptions. [Offer signing history](../proof/offer-signing-history/README.md)

The signing-game reduction uses the time of each verifier lookup. For all offers embedded in one ordered execution, a missing signing record under an enrolled key sets one global flag. A separate outcome identifies an already signed delegation to a subject still unenrolled at its next check. CryptoVerif bounds the global flag under the game’s primitive and query budgets. Applying that bound requires an efficient online mapping from the deployed verification and issuance events, including calls from unsuccessful offers. [Interleaved verification reduction](../proof/offer-signing-reduction/README.md) · [Certified signing games](../proof/certified-signing-game/README.md)

The source verifier’s returned attempts make at most 16 certificate signature calls and one report signature call. Rejection can follow a real signature check, and input rejected by the scalar guard generates no primitive call. The projection retains the original signed message, digest, key, signature and actual Boolean result for each completed dispatch. For any interleaving preserving these source prefixes, the verifier-side registry uses at most 17 queries and 32,681 signed-input bytes per started attempt. The maximum COSE signing input is 16,297 bytes. Other signing oracles, native execution costs and a live mapping to the issuer’s enrollment and signing events require separate evidence. [Verifier query projection](../proof/offer-verifier-queries/README.md) · [Verifier query budget](../proof/offer-verifier-budget/README.md)

From the successful client approval, the proof now identifies the same verifier call that supplied the returned claims. Its signed document, certificate path, verification time and query history jointly determine the approved measurement and challenge binding. The typed public verifier carries these values through its receipt after policy decoding. [Client approval and source queries](../proof/client-approval-query-origin/README.md)

A successful approval has a uniquely owning epoch at its decision, or a binding collision, reused responder key, recorded signing without a corroborating earlier epoch, recorded delegation beyond enrollment, or the signing registry’s missing-input event. The same alternatives hold on the decision prefix. A late epoch start cannot qualify an earlier signature. Applying the result requires faithful signing and verification order and measured epoch records. [Receipt ownership at signing time](../proof/receipt-owner-signing/README.md)

For a finite adaptive receipt observer, the first exceptional poll can now be charged to the packet, binding, key reuse, signing provenance, delegation, or registry. The proof charges a missing signed input at most once per run. Using a separately sampled registry law also charges the difference between its ordered traces and those of the application. This keeps the production mapping and its computational cost explicit. [Adaptive receipt advantage](../proof/receipt-owner-advantage/README.md)

The adaptive receipt bound can compare the fixed client trust root and game-generated signers using the order of enrollments, signings and checks, equality of signer identities and exact inputs, lengths and actual verification results. This preserves the signing alarm at every prefix, even across two different representations of keys. A difference between those ordered pattern distributions still contributes to the bound. Verified lower counts for complete source patterns can provide partial credit. [Comparing signing histories across different keys](../proof/signing-registry-pattern/README.md)

The signing-game calculator derives the verification budget from all started attempts and any additional verifier calls. It counts signings per game-issued handle, including handles that could generate the same public key, and prices all three reduction times. Concrete probability estimates require bounds for the actual resources and primitive operations. [Signing registry budgets and exact calculator](../proof/signing-registry-budget/README.md)

The client source can submit a normalized signer key, original certificate or report bytes and the 96-byte signature to the signing game at dispatch. The verifier uses the returned Boolean and charges the call at submission. Recovering the original complete approval requires aligned replies and the authority and primitive contracts. [Online signing adapter](../proof/online-signing-adapter/README.md)

A finite-storage monitor consumes enrollments, exact signing records and actual verification answers in order. On reaching capacity it preserves the last covered prefix and reports exhaustion. The adaptive supplier receives the prior verification answer, while the internal signing alarm stays with the reduction. The resource proof bounds slot probes, byte comparisons and copies. [Incremental signing monitor](../proof/incremental-signing-monitor/README.md)

The reference signing adapter can give both admitted encodings of one P-384 point the same signer identity. The executable normalizer checks the curve equation before compressing an uncompressed input, so an invalid point cannot acquire a valid signer’s identity just by matching its X coordinate and parity. Applying the result to the deployed verification answer requires point-based native verification. [Signing key identities](../proof/signing-key-identity/README.md)

The concrete client reference path now joins the original signature dispatcher, the P-384 key normalizer and the finite-storage monitor in one checked crate. The monitor records the same preimage, signature and Boolean as the live oracle and assigns distinct positions to repeated identical submissions. Capacity exhaustion leaves later audit coverage unknown while the verifier continues using the actual replies. An attestation authority or formal platform assumption must still account for the enrollment and signing events. [Monitored signature callback](../proof/monitored-signing-callback/README.md)

When audit storage or the observation budget runs out, a previously observed missing signature still counts. An unfinished run without a witnessed alarm counts once as unresolved. The application bounds use the full weight of each experiment, including unresolved runs. Crediting a clear run requires the monitor to reach the end of the same complete event history. [Signing bound with finite audit storage](../proof/signing-capacity-bound/README.md)

The native scalar product and division proofs cover both ECDSA modular products across their full 768-bit input range under ordinary BIGNUM storage, context and allocation contracts. The order inverse caller constructs the Fermat exponent `n−2`. The affine-coordinate proof relates the native unit-Z and general-Z paths to canonical `X·Z⁻² mod p` under their field-operation contracts. The caller and affine proofs depend on the representation and arithmetic contracts of the routines they invoke. Signature unforgeability, platform behavior and the application simulation bound also remain open. [Scalar products](../proof/client-p384-products/README.md) · [Wide modular reduction](../proof/client-p384-wide-remainder/README.md) · [Order inversion](../proof/client-p384-inverse/README.md) · [Affine X](../proof/client-p384-affine/README.md)

After a successful nonzero blinding draw, the client’s six field operations can grow their limb arrays. The proved upper bound across those operations is seven allocations requesting at most 424 bytes of new limb storage in total. The context proof covers all 16 pool offsets, including a pair of temporary descriptors spanning linked blocks. The result requires two spare descriptors, two spare frame indexes, successful allocator and memory services, and the documented object and ABI conditions. Actual heap availability in a deployed run remains open. [Positive allocation and field proof](../proof/client-p384-blind-growth/README.md)

The selected order-inversion routine scans the bits of `n−2` and calls a six-limb Montgomery multiplier 486 times. The release joins those calls to the verified native multiplication modulo the group order. The forward conversion, six-word multiplier and reverse conversion now supply the numerical operations used by the scan. For a valid configured order context, stable objects and successful allocations, the scan computes the canonical inverse for every signature scalar from 1 through `n−1`. The field and order conversion constants have five and six significant limbs respectively. The selected contexts present each in six physical slots. The decoder proof checks the strict input bound `T < modulus × 2^384` for canonical output. The original named-group constructor, group copy and key attachment supply the required values on the successful allocation layout checked here. The same execution establishes the encoded curve coefficients, field one and empty generator precomputation in all three groups. Arbitrary heap placements and initialization states still require evidence. [Group construction and copying](../proof/client-p384-mont-context/README.md) [Forward conversion](../proof/client-p384-mont-encode/README.md) · [Reverse conversion](../proof/client-p384-mont-decode/README.md) · [Inversion schedule](../proof/client-p384-inverse-window/README.md) · [Six-limb multiplication](../proof/client-p384-mont-product/README.md)

The client recodes its two nonnegative ECDSA scalars as signed digits. The point loop associates the digest-derived scalar `u1` with the generator and the signature-derived scalar `u2` with the public key. It computes `u1·G + u2·Q` under the stated point-operation and storage contracts, including when the two digit arrays have different lengths. The group-law proofs below discharge the point formulas. The following results qualify batch normalization and completed coordinate blinding under their field and storage contracts. The object conditions and the partially updated blinding outcomes still require a whole-client argument. [Signed-digit reconstruction](../proof/client-p384-wnaf/README.md) · [Two-scalar point loop](../proof/client-p384-point-mul/README.md)

For the selected P-384 group, HOL Light restates the arithmetic at the original point-add and point-double calls as the standard elliptic-curve group law. The native proof includes both infinity inputs, equal and opposite points, separate and in-place output, and all four combinations of the inputs’ unit-Z flags. Equal-point addition delegates to the same verified doubling method. The field multiplier covers every physical input width from zero to six limbs, including the four-word Comba square and operands padded with zero words. These results require canonical field values, correct coordinate flags, valid live buffers and the recorded helper contracts. [Native point addition](../proof/client-p384-point-add/README.md) · [Native point doubling](../proof/client-p384-point-double/README.md) · [Short Montgomery operands](../proof/client-p384-mont-short/README.md)

For canonical field operands, the native left shifts multiply by 2, 4 or 8 modulo the field prime at the seven reachable calls in the selected group. The generic point-addition path halves its encoded numerator by adding the field prime exactly when that numerator is odd, then shifting the resulting integer right by one. The odd correction can occupy seven words. The linked operations produce the canonical half under the documented storage and expansion contracts. [Modular shifts](../proof/client-p384-field-shift/README.md) · [Coordinate halving](../proof/client-p384-field-half/README.md)

The point-addition failure proof follows the native return from every fallible helper reached in the 82 checked point layouts and arithmetic cases. A failed call can leave coordinates partially written. At all 88 precomputation additions across the selected table widths, the multiplier cleans up its owned objects and passes the error back to ECDSA before affine extraction. The same conclusion holds after any finite digit-loop history that reaches a failing accumulator addition under the recorded storage and helper contracts. The native loop preserves the registers and storage that identify all live allocations. [Accumulator failure invariant](../proof/client-p384-accumulator-errors/README.md) The verifier returns −1. The client’s negative-status path rejects the offer or reaches its allocation-error handler if it cannot allocate the error object. [Point-addition error paths](../proof/client-p384-point-add-errors/README.md) · [Client verdict](../proof/client-p384-verdict/README.md)

The batch normalizer preserves each finite or infinite table point at every count selected by the two-scalar loop. It inverts the accumulated encoded Z as an ordinary residue, then applies two Montgomery encodings before recovering the individual reciprocals. Final affine-coordinate extraction and batch normalization call the same native field-inversion method. For a positive canonical input, it computes the ordinary modular inverse of the supplied numerical residue. The ordinary sliding-window route uses 460 Montgomery products. The fixed-window route uses 486. The subsequent encodings in the batch pass account for the representation of its input. [Field inversion](../proof/client-p384-field-inversion/README.md)

The native certificate profile checks the exact SEC 1 bytes it later passes to the verifier. The linked Rust filter admits only tag 02 or 03 with one 48-byte coordinate, or tag 04 with two. Every coordinate must be below the P-384 field prime. On this admitted domain, the original OpenSSL octet decoder passes X and the specified Y parity to the compressed setter, or X and Y to the affine setter, under its scratch and integer import contracts. Its additional infinity and hybrid formats cannot reach those routes from an accepted certificate profile. Once the decoder supplies a represented point, the client copies its three coordinates and unit-Z flag into a new key and passes that duplicate to the signature callback. This requires successful allocation and the stated storage and field-operation contracts. [Installation and copying](../proof/client-p384-key-copy/README.md) [Certificate byte filter and span](../proof/client-p384-canonical-point/README.md) · [Native octet decoding](../proof/client-p384-point-octets/README.md)

The SEC 1 decoding theorem covers every byte string. When the mathematical decoder succeeds, the bytes represent exactly one finite point on the standard P-384 curve. Every finite point round-trips in both supported encodings. For compressed keys the native setter builds the six-word exponent `(p+1)/4`, verifies the candidate by squaring, and selects the root of the requested parity. For both formats the affine setter stores encoded X, Y and one and tests the curve equation before returning success. The native claims require the documented group, storage and numerical helper contracts. The linked square-root exponentiation computes the required power on a successful ordinary execution. Its one-word route covers every base from 2 through 2⁶⁴−1 in 27 consecutive intervals. The multiword sliding and fixed windows use 452 and 486 Montgomery products respectively. The parent handles field inputs zero and one before this call. [Square-root exponentiation](../proof/client-p384-sqrt-power/README.md) [SEC 1 uniqueness and round trip](../proof/client-p384-sec1-math/README.md) · [Compressed point recovery](../proof/client-p384-compressed-set/README.md) · [Affine installation and curve check](../proof/client-p384-uncompressed-set/README.md)

On the positive named-curve path, the original public-key check decodes both affine coordinates from the copied point, checks their signs and field bounds, and repeats the same curve-equation comparison. Its native writes stay in the caller frame under the documented helper contracts. The selected named, duplicated and key-attached groups all have cofactor one. HOL Light proves that a finite point satisfying the wire curve equation has the full prime group order. [Native verification of the installed public key](../proof/client-p384-key-validation/README.md)

For the selected ARM64 client, the numerical ES384 comparison advances exactly when both signature scalars lie between 1 and the group order minus one and there is a finite P-384 point K with `x(K) mod n = r` and `[s]K = [e]G + [r]Q`. Here e is the unsigned integer represented by all 48 digest bytes, G is the standard generator and Q is the validated signer key. HOL Light proves this equivalence for the expression extracted from the client, using the standard P-384 group and its proved order. Applying it to an execution requires that the decoded key represents Q, the native storage and helper contracts hold, and every reached blinding completes all six field operations after a nonzero draw. The four certificate links and the COSE signature in the historical AWS document satisfy both equations for their original bytes. Changing one bit in each digest caused its numerical check to fail. [Numerical ES384 theorem and native assumptions](../proof/client-p384-equation/README.md)

A single theorem now starts with the signer-key bytes, the 48-byte digest and the undivided 96-byte signature. It uses the actual linked splitter’s first and second 48-byte slices as r and s. Its numerical decision succeeds exactly when the key identifies a unique finite P-384 point and the signature equation has a finite witness, which is also unique. A malformed key or wrong signature length fails the mathematical decision. Applying this equivalence to a running client requires the documented native parser, arithmetic, memory, completion and blinding conditions. [Wire-input signature theorem](../proof/client-p384-encoded-equation/README.md)

On every completed ordinary verification of in-range signature scalars, the digit loop calls the blinding routine exactly once. Its input is a finite, affine-normalized odd table multiple. The caller copies the table point and makes no intervening store before blinding. The three-word representation of encoded one gives its input Z value, while the available writable capacity still needs a separate argument. [One blinding call per signature](../proof/client-p384-blind-caller/README.md)

The digit loop blinds coordinates using a nonzero field element. When all six field operations complete, the native rescaling preserves the point, including infinity. A random-draw failure leaves the point unchanged. A later field failure can return the earlier positive status after partial coordinate writes. A sufficient storage condition makes all six arithmetic operations complete without a heap allocation after a nonzero draw. It includes six-word destinations, a twelve-word scratch buffer and two available descriptors and frame slots at the stated pool position. A fresh group and caller pool need additional capacity to meet this condition in the checked fixture. The full caller must establish sufficient storage, otherwise the application bound must account for the affected executions. [Blinding storage proof](../proof/client-p384-blind-storage/README.md) [Batch normalization](../proof/client-p384-batch-affine/README.md) · [Coordinate blinding](../proof/client-p384-point-blind/README.md)

Both scalar inputs to the native signed-digit recoder now have a bit-length proof for either setting of OpenSSL’s constant-time flag. A flagged BIGNUM requires readable storage through its full capacity. The release also binds all six calls to the prime-field addition routine in the linked point-addition and point-doubling methods. For canonical inputs this routine returns the canonical sum modulo the field prime, including when the sum carries into a seventh word or the destination aliases an input. [Scalar object flags](../proof/client-p384-scalar-flags/README.md) · [Prime-field addition](../proof/client-p384-field-add/README.md)

The linked subtraction proof covers all five calls in point addition, four in doubling and the in-place field negation in point inversion. It proves that canonical inputs give the canonical difference, including when the first subtraction produces a negative intermediate or an input aliases the destination. Successful expansion must preserve existing limbs. [Prime-field subtraction and negation](../proof/client-p384-field-sub/README.md)

The [single-session qualification procedure](../tee/RELEASE.md#observe-a-public-request-from-the-pinned-client) can collect the original challenge and signed offer, encrypted response, matching receipt and exact public output from one run of the selected client. Offline replay authenticates the same offer at the observer’s recorded second and recomputes the receipt. Trust in the historical process and clock comes from the observing host and the independently retained archive digest. This supplies an operator with a way to qualify one reference request. Enclave teardown and the distribution of permitted executions require separate evidence.

For the standard packaged policy, the [client theorem](../proof/attested-client-session/README.md) retains the verifier’s actual clock read and original signed COSE witness through the authenticated response and stdout authorization. The [frame proof](../proof/client-session-frames/README.md) gives the exact ordered bytes sent and received on the client’s stream. The [clock proof](../proof/attestation-clock-window/README.md) gives an all-seconds certificate for a single parsed evidence witness when its interval verifier succeeds. The release replay can independently run its point verifier at each possible second of the observed client window. The [compiler and linked-client comparison](../proof/client-session-build/README.md) covers six named ARM64 ranges and identifies a changed panic diagnostic in the connection routine. Two [native historical runs](../proof/observed-client-native/README.md) reached rejection before the first Noise flight. An operator-approved live run is still required for a positive deployment observation.

Build acceptance now runs eight application proof checkers, requires a fresh
receipt from each, and compares the recorded proof inputs with the release
inventory. The source composition ties private model loading to the model
digest in the offer and the weights used for a permitted response. The selected
ARM64 constructor returns the model pointer and length supplied by the session,
checks cache geometry and clears both working regions. The linked musl proof
covers regular SIMD stores and the hardware zero-block path under explicit
memory, capability-register and DC ZVA semantics.
[Native decoder initialization](../proof/model-decoder/README.md) · [Linked large zero fills](../proof/model-decoder/LARGE-ZERO.md)

For every valid token, the native proof now follows `Decoder::step` through
the embedding call and back to the caller. All 1,024 activation words are the
exact BF16-to-FP32 bit expansions of the selected row in the mapped model.
This requires stable, separated memory containing the approved weight bytes.
With round-to-nearest-even, gradual underflow and masked FP exceptions, the
linked first BF16 RMS normalization computes all 1,024 source-normalized
words, including its integer square root. The three linked BF16 projections then
compute every layer-zero query, key and value row from that activation and the
approved checkpoint. The caller normalizes all 24 query and key heads and
rotates their 3,072 words using the compiled position table. This covers every
legal position and preserves all 1,024 value words. The layer-zero native cache
append stores all 2,048 K/V words in order, preserves earlier entries and
reaches the attention routine with the updated metadata and checked call
arguments. For every valid history length from 1 through 2,048, the linked attention
routine computes the source scores, exponential approximation and normalized
probabilities. Its 2,048 returned value accumulations agree with the source under
NaN canonicalization, preserving the distinction between the two signed zeros.
The layer-zero output projection multiplies those 2,048 words by the approved
weight matrix. The residual addition and feed-forward RMSNorm then produce
the 1,024-word normalized activation. The compiled gate and up projections,
SiLU multiplication, down projection and residual complete the first layer.
For each of the 28 valid layer headers, the linked decoder selects the original
layer-specific BF16 weights, normalizes the hidden state, and computes Q/K/V
and attention. The last cache publication advances the completed position and
resets the pending layer to zero. Attention still receives the original position.
At the normal exit from layer 28, the terminal path uses the final BF16
normalization weights and the tied embedding matrix, then returns all 151,936
public logits with canonical NaN encodings. The native cut checks and a Verus
induction now connect the original embedding, all 28 layers and the public
return to the production decoder model. The cache grows by 57,344 words while
retaining its exact earlier raw bytes. Deployment still requires the platform
to preserve the verified worker floating-point environment.
[Full normal decoder step and assumptions](../proof/model-decoder/DECODER-STEP.md)
[Initial activation](../proof/model-decoder/EMBEDDING.md) · [RMSNorm and FPCR](../proof/model-decoder/RMSNORM.md) · [Native Q/K/V projections](../proof/model-decoder/MATVEC.md) · [Head normalization and rotation](../proof/model-decoder/HEADS.md) · [Native K/V cache append](../proof/model-decoder/KV.md) · [Attention scores and accumulation](../proof/model-decoder/ATTENTION.md) · [All-position softmax](../proof/model-decoder/SOFTMAX.md) · [Output projection and residual](../proof/model-decoder/OUTPUT-PROJECTION.md) · [Feed-forward block](../proof/model-decoder/FFN.md) · [All-layer inputs and cache rollover](../proof/model-decoder/LAYER-ENTRY.md) · [Final public logits](../proof/model-decoder/TERMINAL-LOGITS.md)

The original and framed service generators carry this decoder result through
prompt processing, greedy token selection, stopping, cleanup and return. A
successful uncancelled call returns the production greedy token sequence.
Cancellation and validation errors clear the output. At each ordinary return
the live cache, activations and supplied logits are zero. These binaries leave
an 8,168-byte retired K/V stack interval outside that cleanup. The operator must approve the release. V1 requires the stopped epoch to remain protected until safe reassignment. The epoch may stay protected indefinitely.
[Native generation result and assumptions](../proof/model-decoder/GENERATION-RESULT.md)

For any admitted encoded prompt, the public text result renders the greedy prefix up to the smaller of the policy and physical byte limits, subject to the documented tokenizer errors. On the complete BF16 model, both ARM64 chat entries returned the expected eight-token answer, handled cancellation and accepted a subsequent zero-budget request. The completed input encoder supplies the mapping from the formatted user string to prompt tokens. [Encoder result](../proof/model-decoder/ENCODER-RESULT.md) [Greedy text result and checkpoint runs](../proof/model-decoder/GREEDY-TEXT.md)

The selected service binaries also construct the permitted plaintext after chat returns. Success sends the request ID and the returned byte prefix to the encryption callback. An error or cancellation clears the response allocation and selects just the ten-byte header. The native proof binds the actual plaintext pointer, length, nonce, empty associated data and returned ciphertext length. [Response assembly and sealing boundary](../proof/model-decoder/RESPONSE-RECORD.md) The ARM64 worker uses the returned ciphertext slice for the length-prefixed stream. Short writes advance within that frame, and the linked socket adapter supplies the exact suffix to Linux `sendto`. [Outbound frame and assumptions](../proof/model-decoder/RESPONSE-FRAME.md)

Both service images also carry a successful handshake channel into the receiver and check the opened request before dispatch. With the full model and deployment buffer sizes, each produced an independently authenticated answer, handled invalid input and cancellation, and cleared a reused request buffer on an incorrect tag. [Native encrypted service proof and execution scope](../proof/model-decoder/ENCRYPTED-CHAT.md)

The selected Snow encryptor sends the permitted record through the linked payload stream, authenticates the resulting ciphertext and appends its tag. Both service images pass the wrapper checks for all response lengths, including the complete optimized libc copy. [Outbound transport proof and primitive assumptions](../proof/model-decoder/TRANSPORT-SEAL.md)

The linked ARM64 worker establishes FPCR zero and validates it again before the
service call. Every aligned word in the recorded executable pages either leaves
FPCR unchanged or writes zero, under the ordinary EL0 control-register model.
Applying this property to a deployed decoder requires immutable mappings,
ordinary call/return control flow and platform preservation of thread state.
[Worker guards and whole-image FPCR scan](../proof/machine/fp-controls/README.md)

Native loader and arithmetic contracts, the final security bound and authorization
of a measured client/service pair remain open. [Release acceptance](../tee/RELEASE.md) · [Service composition](../docs/service-composition.md)

## Native Nitro issuance boundary

On the selected service images, the attestation ioctl can return success and still yield an issuer error. The native proof follows the returned response through deserialization, cleanup and the caller's absent-offer branch. A completed failure maps to a missing report under a separately granted setup claim. [Returned device responses](../proof/nsm-returned-response/README.md)

On both selected service images, an attestation ioctl still pending contributes the authorization prefix only. For each returned Linux errno from 1 through 4,095, the native error path records the relevant internal subcode, cleans up its buffers, poisons the issuer handle and takes the absent-offer arm. Conditional on a separate setup grant, the completed public issuance result is Missing. This evidence qualifies an operational failure path. The deployment must still establish the setup grant, timing and return distribution for its actual issuer. [Native failed issuance and stopped prefixes](../proof/nsm-failed-issuance/README.md)

Both selected service images open `/dev/nsm`, send the first `DescribeNSM` request, and decode its raw reply into all seven owned Rust fields for the checked CBOR profiles. An accepted reply sends the original clean descriptor into the guarded worker. For the four rejected profiles, an ordinary successful close on the original descriptor precedes the error return. The wire profiles, allocator contracts and kernel/device premises are stated with the [native Describe response evidence](../proof/nsm-issuer/DESCRIBE-RESPONSE.md).

The selected ARM64 service passes the 32-byte request binding to the Nitro serializer as `user_data`. With sufficient Vec capacity, its field writer preserves the existing prefix and appends `58 20` followed by all 32 binding bytes. An absent option appends `f6`. The pinned host serializer reaches the payload with 26 bytes used and capacity 32. From that state the candidate requests 64 bytes from musl. A live, nonnull return preserving the 26-byte prefix lets the writer commit all 32 bytes and return success with length 58. A null return reaches Rust’s allocation-error handler with alignment one and size 64. Separate native judgments establish the file descriptor, buffers, lengths and ioctl code at `SVC 0`, preserve the decoded document descriptor on typed success and reach the poison store on other decoded tags. A full candidate run under QEMU observes all 14 writes from an empty Vec to the ioctl for each of 256 bindings. With sufficient capacity, the native compact-header writer appends each of the five expected CBOR headers and returns. The complete final-field routine appends the header, the ten bytes of `public_key` and `f6`, increments the field count and returns success. From the canonical 65-byte prefix through `nonce`, it produces the exact 77-byte encoding for any 32-byte binding. A separate judgment follows the final null write’s return through both serde routines to the original binding deallocation call, preserving the completed request. From a successful response allocation the canonical 77 bytes remain intact at the syscall. On both selected service ELFs, full-path symbolic AArch64 execution with Z3 and Bitwuzla checks all fourteen writes for every 32-byte input from the unpoisoned issuer entry through the real ioctl SVC. It allows arbitrary non-overlapping live allocations, including in-place growth, under successful ordinary allocator returns. Given a successful ioctl carrying a canonical single-field Attestation response, both selected service ELFs return precisely the supplied document bytes for every length from 0 through 12,262. This is the full range that fits the 12,288-byte response buffer. A symbolic native copy-loop induction covers arbitrary bytes, and the historical 4,396-byte AWS example is also checked in QEMU. Other response shapes, the heap implementation and allocation-error path, kernel and device behavior, document authenticity and its binding to a particular request remain open. [Issuer, field writer and buffer-growth proofs](../proof/nsm-issuer/README.md)

## Deployment validation and retained assumptions

The [packaged-policy approval theorem](../proof/packaged-offer/README.md) starts from the exact authenticated file written by the normal packager. Its executable decoder accepts precisely the encoding of the supported manifest and six field values with three nonzero PCRs. The host verifier feeds these recovered arrays directly into the same attestation approval call. Release selection checks whether this theorem applies to the signed bytes. Establishing the provenance of the deployed executable and obtaining a fresh accepted offer remain operator steps.

For a successful public-offer helper call, the [historical verification proof](../proof/offer-qualification/README.md) ties the observer’s chosen Unix second and embedded AWS root to the original signed COSE bytes for that approval. The archived AWS sample passed certificate and signature verification at its recorded second. The service-specific claims parser rejected it. A successful offer for the deployed application still needs an operator-approved policy and a fresh challenge.

Separately run the [Nitro acceptance procedure](../tee/nitro/LIFECYCLE.md#validation-and-acceptance):
real attestation, exact EIF/measurements, guest hardening and teardown, real-model
capacity, signed packaging and trusted client-policy distribution. The linked ARM64 candidate proofs above run on a Linux proof host.
The separate upstream SHA-2 library replay still needs sufficient memory if
it is selected as release evidence. Deployment qualification requires the
approved client/service profile and access to the target Nitro environment.

The final theorem remains conditional on its named hardware/firmware,
attestation authority, guest OS, entropy, trusted-client, mathematical crypto and
proof-system assumptions. This target admits the documented timing, access,
traffic and resource leakage and does not promise availability, model answer
quality, or universal physical erasure. Those exclusions do not excuse a missing
application-level proof within the agreed scope.

An additional comparison permits issuer operations between packet operations on an enrolled roster. Both arms retain the active channel phases and the pending issuer grants. The proof bounds the final vote gap by the probability of a reached issuer difference and the primitive price for the combined driver. Applying this theorem to the running service requires its joint observation law and correspondence between the model's enrolled channels and the service's handshakes. [Interleaved issuer and packet theorem](../proof/padded-x86-nitro/README.md#issuance-during-packet-processing)

For a successful addressed handoff, the checked approval and Noise finish routines connect the issuer claim and both recorded flights to the two oriented traffic keys. Launching the matching roster row preserves the issuer state and the other channel phases. On the measured x86 worker, symbolic execution follows the original challenge, handshake inputs, flight buffers and returned transport through the application call for all document lengths that fit the canonical NSM response, under the stated call contracts. Deployment still requires the actual joint law of sampled provider rows and socket returns. [Channel launch and machine-code evidence](../proof/padded-x86-nitro/README.md#from-an-issued-offer-to-the-channel-used-at-launch)

The measured x86 worker now has byte-level checks from canonical NSM GetRandom returns to both responder seed consumers. For a uniform bounded device tape, a new counting theorem preserves the sampled roster law even when the number of discarded bytes before the second seed depends on previously consumed bytes. It carries the resulting multiplicity through the interleaved application comparison. The measured responder carries the same randomness object and vtable through both fills on the accepted handshake path. The first-flight DH receives the original static seed, and the response writer receives the second seed. [Measured ownership and operand check](../proof/padded-x86-nitro/provider-handoff-evidence.json)

On the measured worker a failed static draw stops before the offer write. A failed ephemeral draw after an accepted first flight stops before the second-flight write. [Worker refusal evidence](../proof/padded-x86-nitro/draw-refusal-evidence.json)

A deployed bound still requires the actual joint randomness and timing assumptions, including how failed or incomplete draws enter the experiment. [Responder seeds and roster weights](../proof/padded-x86-nitro/README.md#responder-randomness-and-the-application-comparison)


The exterior comparison permits failures, pending polls and timings to depend on the complete responder device tape. It carries their weighted public observations through the application bound. Separate real and ideal transcript distributions may use different denominators. Agreement on each transcript transfers the bound to an arbitrary host test. Instantiating the release theorem requires deployment evidence for those distributions and the issuer and cryptographic bounds. [Exterior comparison and assumptions](../proof/padded-x86-nitro/README.md#failures-and-timing-correlated-with-device-bytes)

For adaptive first-byte probes on the padded request stream, each arm can now have its own weighted population of schedules. Provided the histories produced by the readiness predictor have the specified model marginals, the application bound increases by at most the sum of the charged fractions in the two arms. Each arm counts a trial once if it reaches an unqualified or mispredicted probe before stopping. Each subsequent choice uses the history actually observed in that run. The release still needs the marginal laws, the timely source of the samples and bounds on those fractions. [Application theorem and replayed cuts](../proof/padded-x86-nitro/README.md#adaptive-request-probes-in-the-application-bound)


For a stock padded response, the ideal sender can prepare fixed ciphertext and later publish it using only ordered worker and instruction-address notices. The measured x86 worker has distinct instructions before sealing and writing. The sender preserves the result over subsequent notices, and every observed writer return requires the three addressed notices in order. Release use requires a timely ideal-arm source of these observations, the original stream enrollment, and correspondence during pending writes. [Measured addresses and stopped-prefix theorem](../proof/padded-x86-nitro/README.md#preparing-and-publishing-a-response-from-instruction-observations)

For one enrolled response stream the simulator now supplies bytes to a peer while a measured write is pending. Every admissible internal queue schedule gives the same external result for the observed transfer notices, and every accepted external prefix has a causal internal schedule. A native VSOCK replay observed the peer 1,024 body bytes ahead of the writer’s last return. The release still requires attribution and timely availability of the notices and an account of other kernel observations. [Pending response proof and witness](../proof/padded-x86-nitro/README.md#peer-reads-before-the-response-send-returns)

A receiver-only construction now prepares fixed ciphertext at enrollment. The issuer-backed version preserves the public stream position across the offer, reply and response. On a completed honest row, the approved client and issuing responder determine both traffic keys and the executable packet driver's fixed-arm vote under the stated provider and public-read conditions. The native Snow replay authenticates the resulting fixed response across a packet that spans the reply and response. [Issued key and vote proof](../proof/padded-x86-nitro/issued_keys.rs) · [Native replay](../proof/padded-x86-nitro/issued-native-evidence.json) A fresh non-debug Nitro launch supplied all eighteen fragment lengths on the parent tracepoint, and the signed module ID and relay bytes matched that connection. Using the construction for the release still requires timely ideal-arm packet metadata with the correct law and a seal budget for every reservation. [Receiver-visible packet proof](../proof/padded-x86-nitro/README.md#receiver-visible-response-packets-on-the-nitro-parent)

The reference receiver can also defer its response seal until its original channel authenticates a canonical padded request. The proof counts zero opens on incomplete frames and invalid outer headers, one open on complete correctly framed requests, and one seal on admission. The stock approved client produces an eligible request after a successful handshake. Applying this construction to the release still requires the deployed joint timing and private-output laws. [Request admission and operation counts](../proof/padded-x86-nitro/README.md#response-preparation-after-an-authenticated-request)

For the measured x86 service, the accepted socket is now traced through both handshake flights, the padded application exchange and the final close. The native loop proof checks how every partial transfer or interruption updates the cursor on that socket. Relating an external scheduler's session ordinal to this process-local lifetime, and assigning probabilities to the return times, remain deployment obligations. [Accepted socket and partial transfers](../proof/padded-x86-nitro/README.md#accepted-socket-and-partial-transfers)

For the measured x86 service, a forked worker can serve at most one connection per controller invocation. The supervisor retries an interrupted wait with the same PID, requests a stop after other unmatched wait results, and parks permanently if poweroff returns. Runtime callbacks, effective kernel isolation, absence of rollback, and disposal at the end of an enclave epoch remain deployment premises. [Machine-level worker lifetime](../proof/padded-x86-nitro/README.md#worker-lifetime-on-the-measured-x86-service)

The x86 image replay also binds the measured service to its guest PID 1. On any finite path through that init invocation there is at most one service launch. After reaping its original child, PID 1 requests Linux restart. A returning reboot goes through normal process exit. This closes the same-init relaunch question for the measured development image under the stated ABI and kernel assumptions. Cross-boot epoch identity, concurrent enclaves and protected memory disposal still require evidence. [Measured PID 1 proof](../proof/padded-x86-nitro/README.md#what-pid-1-does-when-the-service-exits)

For the measured x86 image, the service requests core suppression and descriptor isolation before its first NSM probe. In the packaged kernel, the generic prctl path clears dumpability. A successful fork carries the disabled state into its child's address space. A core attempt with that state returns after signal auditing and before dump preparation. The checked built-in hook registrations delegate the request for every selection and ordering. Before launching init, the kernel requests write protection for their table mappings. Continued protection of the worker state and ordinary kernel helper behavior remain premises. Page reassignment and platform disposal remain separate premises. [Measured service and kernel proof](../proof/padded-x86-nitro/README.md#core-dumps-and-inherited-outputs-before-the-worker-starts)
