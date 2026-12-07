# First fixed deployment profile for the V2 proof

The first deployment instantiation uses the pinned native Linux x86-64
client and policy, measured x86-64 Nitro service and EIF, exact model and
tokenizer, and the archived relay build. Select the local deployment with
IPv4 loopback TCP on the parent and VSOCK from the relay to the enrolled
enclave. The report records the exact artifact digests and PCRs.
[Profile checker](check.py) · [Selected artifacts](evidence.json)

The first honest-client workload uses the existing capture's token
argument of two and the selected service's one session per enclave
epoch. The proof can range over private prompts within the established
capacities. The archived literal prompt is a capture fixture. The request
and response capacities are 16,392 and 61,440 bytes. The producer's
general maximum remains 256 generated tokens, and the existing generic
worker fee still prices up to 962 full-block queries per traffic role.
[Admitted dialogue](../padded-admitted-dialogue/README.md) ·
[Capture setup](../padded-native-v2-protected-capture/README.md) ·
[Worker pricing](../padded-v2-release-pricing/README.md)

This narrows the first deployment to qualify. It retains the authorized
adaptive host and corruption rules and the current event disclosures.

The first qualification requires a trusted serial, fail-stop boundary on
these selected artifacts. The serial-profile receipt identifies the gate
and its independent witness requirement. The archived relay and endpoints
can still perform internal work while a boundary operation is pending.
[Serial profile receipt](../padded-v2-serial-profile/evidence.json) ·
[Serial first-profile scope](../padded-v2-serial-profile/README.md)

## Conditional x86-64 application theorem

The checked application theorem gives a symbolic distinguishing bound under
the assumptions below. It applies to the selected artifacts and workload
limits, including interrupted operations and all observations already
permitted by V2. The theorem ranges over every allowed adaptive host strategy
and terminal test for which the premises hold. To claim a single security bound
for the profile, the same numerical ceilings must hold over that whole class.
[V2 experiment](../../assurance/security-experiment-v2.md) ·
[Checked all-policy application theorem](../padded-v2-all-policy-same-row-ballots/README.md)

One alternative for normalized optional-reply laws covers all terminal
tests at once. Compare the complete stopped journals on aligned original
ticket draws, including every addressed private delivery. The weighted
fraction of draws with different journals bounds every test's acceptance
gap. Applying this bound requires the original execution laws, agreement
with the original scorers at reached absences, and a qualified upper
bound on that fraction for the selected simulator and environments.
[All-test stopped-journal bound](../padded-v2-terminal-view-bound/README.md)

1. **Platform and enrollment.** Assume a conforming x86-64 Linux and Nitro
   execution of the selected artifacts, including the native instructions,
   ABI, CPU dispatch, kernel socket behavior, trusted attestation and
   entropy contracts used by their proofs. The trusted controller
   exclusively owns both enrolled socket legs, enforces the serial,
   one-session, fail-stop boundary, and binds them to the selected relay
   lifetime and enclave. Platform custody preserves the stated trust and
   memory isolation assumptions throughout the epoch and retirement.
   [Selected native profile](../padded-admitted-dialogue/README.md) ·
   [Serial boundary](../padded-v2-serial-profile/README.md)
2. **Faithful execution laws.** Assume the original source and comparison
   tables give the actual conditional distribution of the next complete
   observation and successor at each covered history for each allowed
   action. The ideal source acts on authorized observations available by
   that decision, including the prompt-acceptance bit at its specified
   cut. Private client completion and service confirmation retain their
   separate roles. The tables preserve original random weights and the
   terminal vote at stops, including cases with no reply. Timing samples
   are required only for the credit claimed from them. For example, a
   10 ms read returning a byte in the real run and remaining pending in the
   ideal run must keep its original weight in the comparison. A capture
   can establish that a particular return occurred. A law gives the
   probabilities of that return and the other possibilities under that
   history and action. [Deadline intervals](../padded-v2-deadline-interval-support/README.md)
3. **Conservative credit under the original laws.** Assume the retained
   exterior reserve is certified for the complete lawful action set at
   each positively credited cut, and the per-arm uncovered packet weights
   upper-bound every admitted policy's actual uncovered cuts. Use the
   original singleton packet roster. Give a row zero packet charge only
   when qualified synchronized tables establish matching original
   terminal votes across that policy class for the test. Every other
   row keeps its full original weight. This paired-ballot route uses
   these qualifications as its packet bound. [Original exterior and packet coverage](../padded-v2-selected-release-soundness/README.md) ·
   [Policy-uniform singleton packet bound](../padded-v2-uniform-singleton-middle/README.md)

For the one-session profile, the request controller can keep one gate
entry and update it as each public row or own selection arrives. On the
stock request route, its decision at each prefix can be compared with
replaying the full prior journal. The executable adapter maps the
enrolled native address to the one stock slot. A different address or
an input after retirement leaves the gate unchanged. Reusing an address
in a fresh run still requires custody of that run's own notice pipe.
The registered route, original raw history, host choices and the order
of notice delivery still require qualification. [Streaming request controller](../padded-v2-streaming-prompt-controller/README.md)

At each fresh host consultation the serial selector borrows the original
public history and current signal. It reuses a held action through the
internal emissions of the same turn. For any original run the fresh call
count is bounded by both the fuel and the remaining original input ticks,
discounting an already held action. A uniform bound on the chosen host's
cost per call can therefore price this portion of simulator work across
private environments. The mode adapter must identify the actual cut and
supply the corresponding authorized signal or held action. [Original host consultation proof](../padded-v2-serial-host-consult/README.md)

A deployment with a finite public fuel limit can supply a fully initialized
history buffer before execution. The checked recorder verifies that its unused
slots cover the remaining fuel. It then exposes just the reached prefix,
with at most one descriptor replacement per step and no backing-vector
growth. Initial storage, retained payloads and their lifetimes still need
to fit the resource budget. The joined controller passes this same
prefix to the host and routes its returned action through the installed
seat. [Fixed-storage recorder](../padded-v2-reserved-public-history/README.md) ·
[Integrated controller](../padded-v2-reserved-serial-controller/README.md)

The serial controller also has a trace-level resource bound for dispatch,
prompt and response decisions, public appends, recorded moves, and send
attempts. Requests and responses are mutually exclusive at a cut, so a
uniform bound pays the larger branch cost once per cut. On the single
enrolled wire route the original parser emits a fresh typed completion
notice at most once, even when later polls report a complete record.
An authenticated connection from this adapter to the controller bounds
that notice term by one for the epoch. The unit prices and pipe
correspondence remain deployment premises.
[Enrolled notice bound](../padded-v2-enrolled-notice-count/README.md) ·
[Controller trace accounting](../padded-v2-serial-controller-work/README.md)

The Linux selection entry point takes the original enrolled prompt reader.
Its verified parser accepts the collector's canonical address and Boolean
record across partial reads. Once the complete record has been consumed,
the entry point can use its bit in that same selection. If no complete
record has arrived, a pending gate waits. The release must bind the entry
point to its stock route and qualify the timing and frequency of observable
outcomes on that route. The honest collector emits one prompt notice per
enrollment. With malformed input, the wire gate can retire on trailing
bytes in the same read before issuing a selection. Qualification of a
different reader must cover its own behavior on those reads. [Wire parser and Linux selection](../padded-v2-prompt-wire-gate/README.md)

Across all chunks in one enrollment the verified parser performs at
most 100 byte updates, including a malformed chunk that retires it.
This bounds one component of CPU work independently of host scheduling.
Per-call overhead, system calls and host-visible latency still require
their own treatment. [Wire parser work bound](../padded-v2-wire-byte-work/README.md)

On a matching enrolled address, the nonblocking reader can return at
most 114 bytes across at most 51 positive reads before the descriptor
retires. This includes a full retiring 64-byte read. The focused x86-64
pipe replay reached both limits on a maximum-width refusal record. The
joined controller delivers a completed notice before dispatch at the
selected stock cut. A malformed record or fatal read latches failure
and prevents later stock actions on that enrollment. Would-block and
interrupted read attempts still count toward polling and timing costs.
[Read bound and x86-64 replay](../padded-v2-enrolled-reader/README.md) ·
[Original stock action and failure cut](../padded-v2-enrolled-controller/README.md)

For a fixed serial execution the integrated trace proof counts fresh
host calls, ordinary routing calls, closed checks, retained notices,
descriptor writes, own moves and send attempts on their actual reached
steps. The lazy router also bounds the work inside an ordinary routing
call. Its fallback runs only if both request and response classifiers
miss. Unit prices, permitted resource domains and native costs remain
deployment inputs. [Integrated run accounting](../padded-v2-integrated-run-cost/README.md) ·
[Branch-specific route calls](../padded-v2-serial-route/README.md)

On a signed stopped route the elapsed-time checker can also compare the
recorded prompt consumption with the first committed observer read of
the request. A strictly earlier sample establishes that the trusted
ingress had consumed the bit before the observer entered the wrapper.
The host can choose an action earlier, and the simulator can receive a
notice later. Using this evidence for a decision requires binding the
ingress to the simulator and identifying that decision's own cut.
[Protected native ordering check](../padded-native-first-positive-elapsed/README.md)

**Alternative to exact execution-law correspondence.** For the same x86
profile, qualify a per-arm bound on initial disagreement and a conditional
bound at each subsequent matched cut. The full path comparison charges
the probability of losing agreement on each arm and adds the two charges
to the reviewed model ceiling. This permits bounded modeling error for
timing, failures and successors throughout the admitted adaptive execution.
The ideal simulator still follows the V2 privacy contract. Finite conditional
tables can supply the cut ceilings when their original laws and coverage
are independently qualified. [Transfer theorem](../padded-v2-execution-law-transfer/README.md) ·
[Release inputs](../padded-v2-serial-release-bound/README.md#transferring-a-reviewed-model-bound-to-a-deployment)

For finite kernel graphs the release can check reachable matched cases
itself. It starts from the common initial mass, follows every signed
action, checks Stop at each cut and weights each child's credit by its
actual common mass. An optional journal witness also checks the selected
terminal votes and public projections along all retained edges. Deployment
still requires evidence that the finite kernels represent its original
conditional laws. [Reachable-graph check](../padded-v2-serial-release-bound/README.md#reachable-execution-graph)

A second way to qualify part of the singleton packet is to classify individual
original units. A pass must certify that no allowed strategy can produce
different real and ideal terminal votes on that unit for the selected test.
For a completed transcript the checker credits each distinct, previously
unclassified passing unit once at its original weight of one. All remaining
units keep their full charge. This deduction holds for any selection order.
Statistical extrapolation beyond those units requires a separately qualified
sampling law and a predeclared decision rule.
[Protected campaign replay](../padded-v2-serial-release-bound/README.md#post-plan-campaign-replay)

For an original host tape `z`, let `U/R` be the unresolved singleton row
weight divided by the original roster weight. For each exterior arm
`a` (real or ideal), let `W[a]` be its original attached root weight,
`V[a]` its ticket width to the power of its depth, and `K[a]` its
total retained ticket weight after weighting each certified root reserve
by the original weight of that root. Let `X[a]` be the upper bound on
its uncovered packet attachment weight. The per-tape bound is

```text
B(z) = U/R
     + (1 - K[real]/(W[real] V[real])) + (1 - K[ideal]/(W[ideal] V[ideal]))
     + X[real]/W[real] + X[ideal]/W[ideal]
```

The distinguishing advantage is at most the original tape-weighted mean of
`min(B(z),1)`. The maximum of those clipped ceilings also applies to any
weighting on the original positive support. The release replay can report
`policy_uniform_packet` for the packet term alone. Its opt-in
`all_policy_application_bound` combines all five terms when the signed
original laws also qualify the exterior and uncovered premises for that
policy class. [Complete release replay](../padded-v2-serial-release-bound/README.md) ·
[Clipped tape theorem](../padded-v2-clipped-tape-allowances/README.md)

The fixed profile can now replace exact host-tape weights with simultaneous
lower and upper bounds on their common deployment probabilities. On every
named tape that can occur, the original conditional execution and privacy
premises must still hold. The profile may also admit a bounded amount
of unreviewed tape mass at full cost. A signed release reports the largest
weighted ceiling over all such distributions. [Conditional interval guarantee](../padded-v2-host-law-intervals/README.md) ·
[Release evidence and example](../padded-v2-serial-release-bound/README.md#uncertainty-in-the-deployment-host-tape-weights)

The symbolic theorem needs no chosen acceptance threshold. A numerical
claim about the deployed release needs supported values for these terms.
Release approval also needs a reviewed threshold against which to compare
their sum. The archived captures support particular real execution cuts.
Numerical qualification ranges over both experiments and all credited
actions in the selected profile.

The archived response clock gives two concrete deadlines for checking
a candidate timing assumption. If the original real law puts enough mass
on both sides, concentrating the ideal responses in a narrow interval
forces a distinguishing gap. For an elapsed observation with exactly two
possible times throughout one public view, a public randomized ideal can
instead use the midpoint of the lowest and highest qualified fast-return
probabilities across hidden inputs. Its worst timing-only gap is at most
half their spread. The upper bound extends to two shared conditional laws
over complete observations. Applying it at a deployment cut requires
that the two components reproduce the original joint replies and successors
on each arm, for the particular allowed action and reached history.
[Archived clock thresholds](../padded-v2-timing-concentration/README.md) ·
[Public timing mixture](../padded-v2-public-timing-mixture/README.md)

For an approximate comparison, qualify the actual fast and slow conditional
laws over the full observations and successors on each arm. At a fixed view
and action, the two component discrepancies receive only their shared
probability masses. For a fast-probability interval this yields a calibrated
public weight and a uniform local ceiling. A claimed deployment bound still
needs original evidence for each credited action, including pending, failed
and interrupted operations. [Component comparison and finite evaluator](../padded-v2-approximate-mixture/README.md)

The original finite return tables may list their own occurrences in
different orders. Once their marginals and continuation states are
qualified, an occurrence-indexed coupling can preserve both laws and
maximize the mass continuing on supported equal replies. Deployment
evidence is still needed for the two marginals and for the successor
relation at the reached action. [Coupling constructor](../padded-v2-transport-cut/README.md) ·
[Adaptive original-ticket theorem](../padded-v2-transport-columns/README.md)

On a fixed qualified optional-ticket branch, the maximum local pairing
can retain the full eligible marginal minimum for every complete reply
simultaneously. The action guarantee weights each reply by its child
reserve, and the node guarantee uses the lowest credit among the complete
authorized actions. Raising an adequately supported original weighted root
reserve by `ΔK` decreases that arm's exterior term by `ΔK/(W V)` when
the original denominator is fixed. The release still requires independent
qualification of the prepared branch and its new digests.
[Preparation and proof](../padded-v2-reply-reserves/README.md)

For a branch already selected by signed review, the checker can directly
use its earned authorized root reserves in a separate all-policy bound.
This uses the original action pairings, root qualifications and per-ticket
timing evidence. A new coupling follows the preparation and review path
above. [Audited exterior calculation](../padded-v2-audited-exterior/README.md)

For a target that must hold on every host tape, release planning can solve
the five-term inequality for the largest allowed integer number of bad
packet units on each tape. This identifies when the original evidence
already suffices, when fewer new draws suffice, and when even a zero
packet charge leaves too much exterior or uncovered loss.
[Exact packet headroom](../padded-v2-packet-headroom/README.md) ·
[Signed planning and replay](../padded-v2-serial-release-bound/README.md#choosing-packet-budgets-for-an-application-target)

The alternative primitive-priced route replaces `U/R` with the complete
singleton tester's cryptographic charge. Its premises include quantitative
ceilings for the scoped resources and primitives, including the separate
fixed-public-salt HMAC extraction premise. [Primitive prices](../padded-v2-release-pricing/README.md) ·
[Extraction assumption](../padded-public-salt-extract/README.md)

### A numerical corollary under assumed coverage

For one bounded session, adopt the following hypothetical engineering
budgets in addition to assumptions 1–3 above. The application theorem
fixes the experiment and its terminal test, then ranges over lawful host
strategies on every positive-weight host tape. Each fraction uses its
original denominator. To use the same number for the full V2 claim, fix
one efficient simulator and its coin law per adversary before choosing
the environment. The premises and budgets must then hold for that
simulator across every admitted environment, workload and test. A signed
release replay selects one finite test.
[Application target](../../assurance/security-experiment-v2.md#application-target-and-deployment-obligations) ·
[Common simulator construction](../padded-raw-common-simulator/README.md)

| Quantity | Assumed ceiling |
| --- | ---: |
| Packet rows lacking synchronized terminal votes, by roster weight | 1/65,536 |
| Exterior loss, including unresolved timing and return differences | 1/65,536 in each arm |
| Packet attachment weight lacking qualified coverage | 1/65,536 in each arm |

Substitution gives `B(z) ≤ 5/65,536` on every tape. Averaging therefore
bounds the absolute difference in acceptance probabilities by
`5/65,536`, about 0.00763 percentage points. This derivation allows
arbitrary correlation among the five charges and adaptive scheduling.
The shared responder must start from the qualified common setup, or
enter the comparison at a matched handoff. The bound covers the complete
stopped observation under the selected projection, including wire prefixes,
observable transfer times, scheduling, accesses and resource events. The
simulator can use the addressed prompt bit only after prompt processing
finishes. The local receipt-success marker stays private and service
confirmation has its own cut. The common denominator is an illustrative
choice. The archived x86 captures establish individual observations and
provide no estimate of these five worst-case fractions. The corollary
can serve as a design specification pending deployment qualification.
The strict numerical
proof uses the original packet, exterior and uncovered counts for both
arms.
[Machine-checked numerical corollaries](../padded-v2-x86-coverage-corollary/README.md)

```sh
python3.11 -B proof/padded-v2-fixed-profile/check.py
python3.11 -B proof/padded-v2-fixed-profile/test_check.py
```

If the five ceilings instead describe the reviewed model, a deployment
with one additional conditional mismatch allowance of `1/65,536` on
each arm and exact agreement at every other cut has an application
ceiling of `7/65,536`. This uses the same original host population and
assumes the additional per-arm allowances hold for every still-matched
history and admitted action. If several stages can differ, the transfer
theorem composes their conditional survival probabilities. A bound on
one stage alone does not cover repeated mismatches. A deployment target
of `5/65,536` would require tighter model costs or tighter transfer evidence.

As a planning example, retain that target of `5/65,536` and assume a
65,536-unit packet population on one tape with 60,000 certified good units,
no certified bad units and no stronger packet ceiling. If the four fixed
charges sum to `4/65,536`, at most one bad unit fits. At 1% false-approval
risk the minimum all-pass sample takes 4,982 draws. If replay instead
qualifies a fixed sum of `2/65,536`, three bad units fit the same target
and a freshly precommitted plan needs 3,785 draws. These figures assume
the stated populations, fixed charges and uniform sampling without
replacement. [Sampling calculation](../padded-v2-residual-sampling/README.md)

A predeclared all-pass sampling rule can quantify the risk of accepting
these budgets when a stratum exceeds its ceiling. Independent draws from
each original law suffice. The proof also covers dependent draws when
the conditional chance of another pass stays at or below the specified ceiling
after each all-pass prefix. Both cases require classifiers sound for the
entire claimed policy and workload scope. [Conditional sampling theorem](../padded-v2-zero-miss-budget/README.md)

For the packet term, a signed release review can now identify
synchronized passing rows before sampling. The remaining sample tests
whether any lawful policy can produce differing terminal ballots on each
drawn row. Its probability calculation retains the full original roster
denominator for the charge budget. [Residual packet qualification](../padded-v2-residual-sampling/README.md)

### Archived observations for the fixed x86 client

Six retained non-debug Nitro launches exercised the selected x86 client
and EIF with the `hello` two-token workload. Offline replay verified all
six signed offers at their recorded times. Across the archives, the
observer recorded 135 socket returns, six complete response frames and
six receipt frames. The baseline pair also reproduces the deadline check
over 46 prefixes. Instrumentation varies across the archives. Nitro
attests the offers, while the host observer recorded the clocks, socket
calls and process events. Qualifying an edge for the serial release still
requires the signed route and graph endorsement. The six observations
supply no sampling law for the deployment.
[Archived sessions and replay commands](../padded-x86-nitro/README.md) ·
[Baseline deadline evidence](../padded-admitted-dialogue/deadline-evidence.json)

For an x86 deployment with a qualified finite source of weighted
occurrences at each covered history and action, the release checker can
now derive conservative class probabilities from partial outcome labels.
The archived sessions supply neither that original weighting nor an
ideal-arm population. [Weighted occurrence qualification](../padded-v2-serial-release-bound/README.md#lower-bounds-from-original-weighted-occurrences)

### A conditional x86 budget for the public response decision

One candidate for this serial profile always enables the stock send at a
qualified addressed response selection. Its public program, address routing
and rule stay fixed across environments. The weighted rows must realize the
original joint law of setup and simulator randomness, with positive total
weight in each environment. Suppose that, in **each** environment in scope, at most
`1/65,536` of the original run weight remains unresolved and at most
`1/65,536` belongs to qualified response rows with an absent prepared
record. Each ceiling uses the entire original population, including
stops. On credited rows the source and simulator agree up to the
response decision, and agreement there must extend through the remaining
run. Clean rows must have no first discrepancy through their stop.

Under these assumptions the original alternate packet driver's stopped
vote and this candidate's stopped vote differ in acceptance probability
by at most `2/65,536` in each environment. The negative-prediction count
is zero, so only absent preparation and unresolved weight contribute.
The ceilings are illustrative assumptions. Using this comparison in a
release still requires matching its original executions, setup, host
policy, timing and stop observations to that release. The archived x86
session counts above do not establish either ceiling.
[Original weighted vote and marginal bounds](../padded-v2-response-risk/README.md)

Timing evidence can qualify individual occurrences in this profile. For
example, suppose each arm's original table has 100 equally weighted
positions for one complete timed reply. If the checked coupling pairs
corresponding positions, 99 pairs have definite timing on both sides,
and their supported child has full reserve, this reply retains 99 of
100 units. The uncertain pair keeps its weight. Different pairings
require their own edge calculation, and the observed x86 archives alone
do not supply either arm's table of probabilities.
[Original occurrence timing replay](../padded-v2-occurrence-timing-coupling/README.md)

A release can extend a reviewed bound to the installed simulator under
explicit endpoint assumptions. For example, suppose on **each**
positive-weight host tape that the reviewed real-to-ideal bound is at
most `7/65,536`, the reviewed ideal and the alternate packet driver's
acceptance probabilities differ by at most `1/65,536`, and that tape's
installed response comparison meets the `2/65,536` bound above.
The real-to-installed acceptance gap is then at most `10/65,536`
for the selected environment and test, with the original host tape law.
These are simultaneous illustrative ceilings on the same release.
Claiming the result across environments requires the same installation
and suitable bounds in each one. [Signed release composition](../padded-v2-serial-release-bound/README.md#apply-the-bound-to-an-installed-response-simulator)
