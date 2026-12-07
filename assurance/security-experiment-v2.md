# Security experiment V2 with a shared measured responder

V2 asks for application security relative to a trusted Nitro responder available
on identical terms to both experiments. This is a separate theorem target.
V1 remains the archived target for its existing proof selections. This document
adopts V1's parties, corruption restrictions, exact observation boundary,
private ideal application operations, budgets and stopped-prefix requirement.
It changes setup and the public handshake part of `Start` and `Connect`.
[V1 specification](security-experiment.md)

## First qualification profile

Select the padded native x86 client and measured x86 Nitro service before either experiment can receive private input. Both use the compiled Snow `Noise_NK_25519_ChaChaPoly_SHA256` suite. The service uses NSM entropy and the linked default DH, cipher and hash providers. The trusted client launcher verifies the operator signature on the exact policy, requires the selected policy and client digests, then executes the checked client with the checked policy. The client requires a fresh approved offer for the specified deployment and PCR0–2 before reading its prompt. Both arms use this same profile throughout. Qualifying another provider or build is a separate instantiation. Instruction-level claims retain their CPU dispatch premises. [Selected profile and launcher](../proof/padded-admitted-dialogue/README.md)

The first deployment instantiation fixes the model, tokenizer, relay build,
local IPv4 loopback TCP and VSOCK route, one session per enclave epoch, and
the honest client's two-token argument. The selected capacities and the
producer's general ceiling still govern the admitted service interface.
The scope ranges over allowed work and stops in this profile. It retains
the original adaptive host, corruption rules and disclosures. Conservative
timing and failure allowances can be used in the same inequality once the
actual laws justify their weights. [First fixed deployment profile](../proof/padded-v2-fixed-profile/README.md)

The first qualification additionally uses a serial, fail-stop boundary
for admitted application operations. A trusted controller owns the one
enrolled session and admits one operation at a time. A pending operation
can be inspected, returned or stopped at its original invocation.
The first boundary failure or interruption retires the session and
retains its reached prefix. Retrying requires a separate enrollment.
The serial gate must be installed on the exclusively controlled route.
Internal relay and endpoint activity remains part of the native
observation laws. These first-profile simplifications remove concurrent
application calls and in-session recovery from the proof. A host-triggered
stop and its observations still fall within the scope. A pending operation
holds the application gate until it resolves or the session retires.
[Serial first-profile scope](../proof/padded-v2-serial-profile/README.md)

The protected serial capture uses both enrolled socket legs through the
same gate. It checks a signed installation before collecting and binds
the exact stopped gate and socket records to the same authorized
enrollment in the independent observer's review. The projection accounts
for committed frame prefixes and records an outstanding callback at the
gate boundary. For a nominated last response receive the review binds
the original callback ordinal, returned bytes, wrapper clock samples,
and the digest of the complete independently supplied model frame.
Qualifying a native syscall entry or timing observation requires its
own evidence.
[Serial capture and endorsement](../proof/padded-native-v2-serial-qualification/README.md)

A signed pending nomination identifies the original receive and its
reached response lane. A separate timing endorsement binds the same
receive to the selected timing source, socket, wrapper entry, kernel
entry and pending sample. The release replay can check returned,
terminal and pending projections against the signed stop and an
endorsement of the exact experiment arm, host tape, roster attachment,
profile and fuel. Reply visibility and matching remain obligations of
the two deployed conditional laws.
[Pending-cut replay](../proof/padded-native-v2-signed-pending-cut/README.md) ·
[Release replay](../proof/padded-v2-serial-release-bound/README.md)

Guarded capture checks that the upstream TCP peer belongs to the
signed relay process and pinned executable. It binds samples at the
original operation ordinals to the stopped review. When the installation
binds the launch CID, the gate also checks the connected VSOCK peer
against that CID and the selected guest port. Exclusive route ownership,
the live hardware witness and effects between samples still need
deployment evidence.
[Upstream relay custody](../proof/padded-native-upstream-relay-custody/README.md) ·
[VSOCK peer custody](../proof/padded-native-vsock-peer-custody/README.md)

A cooperating trusted controller can reserve the original signed launch
before capture. The local active latch survives failure, and reusing the
same launch is refused after observer-approved retirement. The controller
depends on a shared trusted store and actual post-exit Nitro inventory.
The signed readiness review can bind the original pre-forwarding
listener and Nitro measurements to the same launch and lease.
[Local launch custody](../proof/padded-native-serial-launch-custody/README.md) ·
[Launch readiness](../proof/padded-native-serial-launch-readiness/README.md)

The weighted serial application proof uses the same enrolled timing
driver in both packet orientations and prices its full timed journal
test and machine fuel. It keeps the original weight of each run whose
attachment lacks a qualified typed cut, including an early failure
whose response and timing remain unresolved. For an independently
qualified response receive that returns before any pending observation,
the driver applies the original receive in one step and records its
committed callback. The existing timing permit governs the wrapper
samples in that step.
[Weighted serial application bound](../proof/padded-v2-serial-direct-application/README.md) ·
[Signed return cut](../proof/padded-native-v2-signed-return-cut/README.md)

A signed early terminal receive keeps the original failed callback and
reached response prefix. The verified terminal driver can retire the
gate while preserving the journal when independent evidence qualifies
the failure as silent. In the terminal application theorem, an
unresolved terminal at a reached cut makes the original attachment
uncovered in that arm.
[Signed terminal cut](../proof/padded-native-v2-signed-terminal-cut/README.md) ·
[Weighted terminal application](../proof/padded-v2-serial-terminal-application/README.md)

The optional-ticket comparison can match a licensed silent stop to the
actual terminal cursor. A missing reply remains absent. The original
absent-result ballot must equal the test on the reached journal, and
the exterior comparison retains its charge for missing replies. The
deployment needs the original optional-ticket law and its cut-specific
authority to use this comparison.
The weighted optional-ticket application uses both arms' original
attachments and the exact terminal-aware packet fee. Uncovered rows
retain their original weights in both arms.
[Qualified silent-stop law](../proof/padded-v2-silent-stop-law/README.md) ·
[Weighted optional-ticket application](../proof/padded-v2-optional-ticket-application/README.md)

At a qualified direct return, the timing proof identifies the original
ticket using the chosen public action, complete reply and successor cursor.
The bracket comparison gives a reply zero retained credit if a matching
occurrence in either original arm lacks a definite source observation.
Release replay can apply that rule to an independently selected observer's
signed assignment to the exact original actions and tickets. For a committed
native return it can also recompute the exact observation, bracket, complete
reply and public projection from the guarded route. The original ticket
laws and their weights still govern the ballots. The selected source and
the authority for each bracket remain deployment qualification inputs.
[Source-qualified bracket credit](../proof/padded-v2-source-bracket-credit/README.md) ·
[Signed timing replay](../proof/padded-v2-serial-release-bound/README.md#signed-timing-credit)

For the serial driver, each positive-weight original host tape fixes
the same policy, enrolled sources and terminal test for
both arms. The aggregate bound uses the original tape weights. A uniform
allowance for every such tape also bounds the aggregate for any original
tape weights. The real and ideal reply and timing laws still need
qualification at every covered cut.
[Serial host tape comparison](../proof/padded-v2-serial-terminal-host-mixture/README.md) ·
[Optional-ticket host tape comparison](../proof/padded-v2-optional-ticket-host-mixture/README.md) ·
[Uniform support bound](../proof/padded-v2-optional-ticket-uniform/README.md)

The selected-action cost proof establishes each tape's conditional
allowance from a certified graph and the exact original packet attachments.
A positive row needs exterior authority to retain reserve. Packet coverage
has its own reached-cut obligation, with the full original uncovered weight
charged for unqualified rows. The resulting per-tape theorem supplies the
premise of the uniform bound.
[Selected optional-ticket release proof](../proof/padded-v2-selected-release-soundness/README.md) ·
[Original exterior root authority](../proof/padded-v2-serial-release-bound/README.md#original-exterior-root-authority)

For the terminal singleton roster, the release replay can check signed
costs against the original tester's verified callback budget. It prices
selection and replay at the original fuel, includes each primitive role's
invocation cap and complete overhead, and checks the resulting modeled
work against the declared pricing limits. Deployment qualification supplies
the applicable prices, overhead, invocation caps and clock conversion.
[Terminal tester meter](../proof/padded-v2-serial-terminal-tester-work/README.md) ·
[Signed tester costs](../proof/padded-v2-serial-release-bound/README.md#signed-tester-costs)

The signed release review can bind the exact launch lifecycle, both
original arm laws per tape, the primitive assumptions and ceilings, and
the scope and target approved by the reviewer. Complete authorized public
action sets allow one minimum exterior reserve to cover every lawful
choice at a covered view. The same checked graph can justify the original
optional-ticket exterior ballots and weighted roots for every lawful
policy. The application theorem composes that graph with the original
per-policy packet, resource and primitive premises to give one normalized
bound for the admitted lawful policies and original tape weightings on
qualified support. Applying the theorem to deployment requires evidence
for those per-policy premises.
[Signed release review](../proof/padded-v2-serial-release-bound/README.md#signed-release-review) ·
[Complete action sets](../proof/padded-v2-serial-release-bound/README.md#complete-public-action-sets) ·
[All-policy certificate](../proof/padded-v2-all-policy-action-certification/README.md) ·
[All-policy application theorem](../proof/padded-v2-all-policy-optional-application/README.md)

For the first DDH hop, the replay can check a reviewed uniform nonzero
sign-class bound plus the exact correction for replacing both endpoint
samplers. The review supplies the original reference law, encoded-point
correspondence, and a cost bound for the whole uniform-reference tester.
The fixed-public-salt extraction keeps its independent quantitative premise.
[Clamped X25519 sampling transfer](../proof/x25519-signed-class-variation/README.md) ·
[Original weighted DDH endpoints](../proof/padded-first-ddh-weighted-transfer/README.md)

If the original paired final ballots can be qualified, the packet proof
can instead use their disagreement mass. It preserves the original
weighted roster, test, and fixed ideal suffix during the comparison. The
first singleton release replay can charge each unresolved row at its full
original weight. The all-policy proof composes these qualified paired
ballots with the original exterior graph and tape weightings. A qualified
modeled optional table can supply the original ballot for its arm. Missing
or unqualified orientations retain their full charge.
A qualified deterministic trace also gives the same original ballot by
replaying its chosen tickets, typed replies, and precise fuel down to the
terminal test. Its source still needs original transition authority.
Synchronized modeled tables can prove the paired ballots agree across
all lawful adaptive choices on qualified support. They preserve the
original test inputs or match the two original absence ballots.
For the selected terminal test, the release replay can report a packet
ceiling common to every lawful adaptive choice by charging each
unsynchronized row at its full original weight. The report retains the
original tape denominator and gives the maximum over its positive
support. The complete application bound also requires the original
uncovered and exterior charges.
[Same-row ballot theorem](../proof/padded-v2-same-row-ballot-bound/README.md) ·
[All-policy paired-ballot theorem](../proof/padded-v2-all-policy-same-row-ballots/README.md) ·
[Modeled ballot sources](../proof/padded-v2-modeled-ballot-source/README.md) ·
[Original terminal traces](../proof/padded-v2-deterministic-terminal-trace/README.md) ·
[Synchronized ballot agreement](../proof/padded-v2-synchronized-ballots/README.md) ·
[Uniform singleton packet bound](../proof/padded-v2-uniform-singleton-middle/README.md) ·
[Direct packet pricing](../proof/padded-v2-serial-release-bound/README.md#direct-packet-price-from-original-paired-ballots)

The release calculation binds the checked serial profile and proof
to the independently selected original tape law and per-tape price
requests. Both packet arms supply their original uncovered weights.
The calculation resizes each arm's ballot denominator by exact integer
factors and applies the selected release threshold to the weighted bound.
When the selection includes a signed route witness, the calculation
replays both endorsements and verifies the selected launch CID and a
reached upstream operation with its VSOCK peer sample.
The compact optional-ticket audit preserves the original weighted
marginals and credits only complete replies with one original successor
in each column. The original pairing supplies the corresponding
continuation mass. Absent replies retain their original charge.
An independently reviewed public-view policy replay can select the
original action at each reached cut. Both arms use the same tape and
public view. A missing action witness earns zero continuation credit.
The release can bind each cut evidence file to its original tape,
packet row, attachment and selected proof.
The arithmetic depends on qualification of the underlying native laws
and tester costs.
[Serial release bound replay](../proof/padded-v2-serial-release-bound/README.md) ·
[Compact credit proof](../proof/padded-v2-optional-pair-credit/README.md)

For each one-request dialogue, admission occurs when an authenticated, well-formed outer request reaches the protected handler. Allocate the fixed public workspace before opening the request and retain it through prompt parsing, model steps, rendering and cleanup. Only the layout and bounds are public. At the addressed response phase spend the single send attempt for every ordinary handler return, including private rejection, cancellation and failure. Encode the status and result inside the padded encrypted record. The simulator schedules this attempt from the public phase and address. Neither admission nor the private status adds a leakage event. Pre-admission failures, partial writes, stalls and stopped prefixes retain their existing semantics. The phase rule fixes logical order. The experiment still observes time under its original observation boundary. [Workspace and response proofs](../proof/padded-admitted-dialogue/README.md)

A stopped host test can compare the time between its final request-send return and its first positive response read against a public deadline. For finite weighted real and ideal populations it suffices to compare zero and the observed elapsed times in either population, keeping stopped runs in each denominator. The two recorded native launches with identical prompt and token budget gave distinct elapsed samples. Applying this test to the release requires the actual joint law of the selected host observations in each arm. [Checked observer, theorem and native replay](../proof/padded-admitted-dialogue/README.md#response-timing-on-the-native-profile)

For fixed weighted trace laws, a common deadline rule can choose its threshold from the complete permitted public history at that cut. The exact worst gap for these tests comes from optimizing each public view independently and summing with the whole-population denominators. This avoids enumerating combinations of deadlines across views. When a deadline changes subsequent trace behavior, the changed trace law needs its own comparison. [Weighted deadline theorem](../proof/padded-admitted-dialogue/deadline.rs)

## Shared setup and allowed operations

Fix the artifact tuple P and a single resource specification R(P) before
selecting the adversary. Each experiment gets its own instance drawn from the
same joint setup law. This includes the full platform state, clocks, randomness,
co-tenancy and any auxiliary access actually granted to the environment.
Matching a PCR or possessing two genuine signing devices alone does not imply
this setup condition. Within one experiment all participants use the same
registry, scheduling interface and epoch budget.

| Actor and operation | Authority and observable effect |
| --- | --- |
| Trusted provisioner at Start | Allocate at most one measured prefix for an admitted epoch, with P's deployment and channel limits fixed. Debit the real launch, setup and failure costs. Refusal, delay and permanent stalls are possible. |
| Host, relay or corrupt client | Use the ordinary addressed stream and V1 scheduling actions. Choose challenge or first-flight bytes, interleave connections, truncate deliveries or stop. Receive only wire bytes and the existing leakage events. Every attempt spends its actual resources. |
| Measured responder | Read the challenge, generate a fresh Noise key pair, derive the offer binding from challenge, public key and deployment identity, and internally request genuine evidence for that binding. Use the retained responder for the addressed first Noise message. Offer and reply writes can fail or stop after any prefix. |
| Trusted continuation | Keep the established server transport in the same protected epoch under the existing one-request limit. The transition to application processing is internal. A partial write can leave pending state; it gives the host no handle. Stop or disposal follows the V1 custody contract. |
| Honest client | Run P's challenge generation, policy and evidence checks and Noise initiator with its configured clock and entropy. The handshake precedes reading the application prompt. Keep the addressed client state for the application continuation. |
| Trusted client prompt completion | Make one addressed bit available to the public observer in both arms and to the ideal simulator at the completion cut defined below. |
| Trusted client response completion | Mark local completion once inside the addressed client as defined below. |

### Prompt acceptance

After the authenticated honest client finishes processing the prompt, V2
permits one disclosure on the existing session address. The bit is true if
the client accepted the prompt and formed its request, and false if prompt
processing finished without forming a request. The prompt contents, exact
length and rejection reason remain private. Only the existing public session
address and the bit enter the disclosure. V2 permits the same observation in
the real and ideal experiments at the same logical cut. The disclosure adds
no request frame bytes.

For an accepted prompt the disclosure is available before the first request
write attempt. It records request formation even if that write later stalls,
fails or is stopped. A run that stops before prompt processing finishes,
including a prelude failure before the prompt is read, has no disclosure.
Each session can disclose the bit once. A later poll, write retry or overlapping
session cannot revise it or move it to a different address. The bit conveys no
extra permission for delivery or for observing later control flow.

The selected x86 client has checked instruction cuts for a terminal prompt
read error, UTF-8 refusal, encoder refusal and successful request formation.
These cuts identify a location for the permitted event on each ordinary
return. They leave the source of the event and its delivery to the deployed
observation interface as a separate premise. [Native prompt completion cuts](../proof/padded-x86-nitro/README.md#prompt-acceptance-completion-cuts)

The checked request controller uses the notice at the addressed stock
request decision. Pending sessions wait. A consumed notice stays consumed,
and operations at other addresses preserve it. At a qualified honest request
cut, the notice-based controller makes the protected source's request
decision and reaches the same alternate application state. This step uses
the original request, enrollment and public routing conditions. [Prompt completion and application refinement](../proof/padded-prompt-acceptance/README.md)

The typed history adapter derives prompt readiness from reached notices and
the controller's own prior selections. A lookup before trusted completion
waits. The lookup keeps each session separate and consumes its decision at
most once. Projecting the extended history onto raw observations preserves
every original row. Deployment must bind the trusted notice and addressed
selection to their actual cuts. [Causal prompt history](../proof/padded-causal-prompt-history/README.md)

At a matched stock-request cut, the application controller now derives its
request decision from that prior journal. The checked transition matches the
original packet successor and records the addressed selection, leaving that
notice spent. The native scheduler still has to supply the reached journal
and corresponding protected enrollment. [Stock request from the typed journal](../proof/padded-causal-prompt-request/README.md)

### Trusted client response completion

The trusted honest client records one internal completion event on the
original session after authenticating and decoding the response and after
the local write of its complete receipt succeeds. A pending or failed receipt
write produces no event. Each session can record it once. The event marks
local progress for every authenticated, decoded status. Existing status,
custody and delivery gates still determine when an addressed private result
reaches its recipient. The public observer and simulator continue to receive
the permitted wire and scheduling events.

Service confirmation has its own event. It requires the service to read a
complete receipt on its addressed stream and match it against the retained
response. The client can complete while the service read is pending or later
refuses. The two events can occur in either order under interleaving. A stop
retains only those events reached so far.

The checked client transition emits the marker once and leaves the service
state intact. The selected native client reaches its receipt-success edge
before result allocation and stdout handling. The private output check
still requires authorized delivery and qualified output completion.
Deployment needs trusted event delivery at the original session's native
edge. [Checked client transition](../proof/padded-client-completion-event/README.md) · [Native receipt-success edge](../proof/padded-client-completion-native/README.md)

The joined client history enables receipt and private output callbacks only
after the original session selects an accepted prompt. It preserves the
order of those callbacks and limits each session to one completion. The
public prompt replay uses only its own projected inputs and omits private
callbacks. Matching this history to a release still requires attribution
at the actual transport and output cuts. [Joined stopped history](../proof/padded-client-event-history/README.md)

The native event adapter projects generated breakpoint stops at the two
archived x86 mappings into the compiled client controller. Its stopped
replay checks both completion orders and the refusal paths. A live deployment
must obtain the stops from the trusted x86 controller, retain the original
enrollment, and include the tracer's effects in its timing and scheduling
law. The collector is implemented and its process and descriptor checks
have been exercised on the Linux proof host. A native x86 witness still
needs to exercise the hardware breakpoint path. [Native event source and joined replay](../proof/padded-native-v2-event-source/README.md) · [Live collector](../proof/padded-native-v2-live-events/README.md)

The trusted ingress keeps the two collector channels separate and retains
partial records until the enrolled notice is available. The protected
witness checker binds its journal to the same signed challenge, enclave
launch, address and socket archive. Its causal bounds use the actual ingress
time as an upper bound on the native event. Independent endorsement and a
live selected x86 run remain required for this fixture.
[Addressed pipe ingress](../proof/padded-native-v2-event-ingress/README.md) · [Protected live witness](../proof/padded-native-v2-live-qualification/README.md)

The protected capture workflow binds the accepted socket to the collector's
traced child and rechecks the sealed image and stream ownership before each
inbound flight. Its original socket log supplies the clock for the separate
notice journal. Linux rehearsal reproduced the archived wire bytes and
rejected crossed sockets. The approved hardware run remains outstanding.
[Protected capture workflow](../proof/padded-native-v2-protected-capture/README.md)

For a stopped collector, the protected replay binds consumed notices to the
original socket-call prefix and stop sample. A pending send contributes only
an earliest possible delivery time. Partial or unread notices remain
unresolved, and the replay keeps service confirmation separate. The tests
cover real short reads and stopped pipe ingress.
[Protected stopped capture](../proof/padded-native-v2-stop-capture/README.md)

The stopped capture also has a protected endorsement format. The independent
observer signs the exact reached socket and notice records under the
operator-approved profile. An early stop can leave the challenge incomplete.
A pending send and its later returned send have distinct endorsements, and
service confirmation stays unresolved. [Stopped capture endorsement](../proof/padded-native-v2-stop-qualification/README.md)

A licensed response receive or send can supply a typed public row from the
verified stopped socket prefix. The row carries the original clock samples
and committed bytes, or the reached pending status. An unavailable
observation stays absent. Retention still requires equal complete replies
and a supported pair of actual successors. [Native typed stop rows](../proof/padded-native-typed-stop-rows/README.md)

For the selected response receive, the stopped native cursor identifies the
original addressed header or body lane and the remaining read demand. A
committed return appends the exact physical row and advances only that
lane. An empty return closes the lane, while a pending call supplies no
physical return. The correspondence uses the reached model frame and original
selected action. [Native response receive successor](../proof/padded-native-stop-successor/README.md)

The physical pending check retains the selected receive, original signal,
and reached call identity in a separate outstanding slot. Recording the
licensed pending observation leaves the raw state and channels intact. A
licensed return of the same call clears the slot and takes the original
receive transition. [Outstanding native invocation](../proof/padded-native-pending-invocation/README.md)

The scored adapter checks both first appends at an authorized physical
pending cut and its matching receive return. Each costs one machine fuel
unit. Pending preserves the raw packet history, and release records the
original scored packet row. The return's clock fields, repeated pending
probes and interleaving at that cut still need deployment correspondence
or discrepancy allowances. [Scored physical pending adapter](../proof/padded-native-pending-scored/README.md)

Repeated pending observations of the same physical receive can use the
same outstanding slot. Each selected probe needs its own matching source
grant and a clock sample at least as recent as the last pending sample.
The checked adapter preserves the receive origin and raw packet history
at every such probe. The same-call return must follow the latest pending
sample. [Licensed repeated pending probes](../proof/padded-native-pending-repoll/README.md)

For deployments admitting operations alongside a pending receive, a
separate authorization can allow an ordinary control observation. One
local step records its exact typed result and preserves the raw state,
the original receive, and its latest pending sample. A matching receive
still uses the original return path.
[Control observations during a pending receive](../proof/padded-native-pending-auxiliary/README.md)

That extended driver records the control result in the full timing-aware
journal and preserves the same certified packet return. Both weighted
application arms use the extended driver and its exact fee. This proof
applies to profiles that allow the independently authorized control
operation during a pending receive.
[Application with pending control observations](../proof/padded-native-active-timing-application/README.md)

An independently authorized timing observation can accompany the original
receive row at that same first append and one-unit fuel debit. The joined
reply preserves the exact bytes or EOF, native clock fields and private
projection. A host using this complete reply needs a policy and conditional
law over the timing-aware history.
[Authorized timed receive](../proof/padded-native-scored-timed-return/README.md)

The timing-aware driver selects fresh actions from the complete authorized
journal. It retains the independent receive intent required for pending
probes and appends a qualified timed return with the original packet and
private fields. The experiment constructor exposes that exact driver,
policy and terminal test to the weighted proof. Deployment must qualify
the timing-aware tester's complete work and both conditional laws.
[Timing-aware session](../proof/padded-native-timing-aware-session/README.md)

The timed application theorem uses that session as the original scored
tester in both packet orientations. It initializes an empty receive
slot, uses the full-history test and prices the same driver and fuel.
Covered attachments identify its exact first journal cuts. Uncovered
attachments keep their original weight in either branch allowance.
[Timing-aware application bound](../proof/padded-timing-aware-application/README.md)

The archived relay clock and native call order give causal brackets for
prompt acceptance and, on the capture with qualified client exit, local
receipt completion. For a stop at any deadline the checked classifier keeps
exactly the prefix states feasible under both brackets and their order.
The weighted comparison keeps each reached row's original mass and
proves the minimum and maximum acceptance counts allowed by the brackets.
A live delivery law must still account for the tracer and for sessions
whose events remain unresolved. [Causal client event brackets](../proof/padded-native-v2-event-brackets/README.md)

The resource boundary on the server is the measured public protocol prefix,
from the challenge read through the result of the handshake reply write.
P selects the genuine issuer, its pinned root and the measured deployment.
Queued bytes and live state retain their original location and ownership across
blocked operations under the transport and platform semantics. At handoff, the
application experiment owns the continuation. The simulator cannot use this
port to submit an honest prompt to a real inference service or ask it for an
application answer. Authorization of private delivery remains with the ideal
functionality.

The public port includes no operation to choose raw report data, request a
signature on an arbitrary binding, read a private key, clone an epoch, or
extract or retarget its transport. A corrupt client retains its ordinary
client-side state. It receives the same public service access as an honest
peer. Additional issuers, retries outside the epoch budget or special timing
information would need explicit inclusion in both resource laws.
[Measured prefix and capability boundary](../proof/ideal-attestation/MEASURED-PRELUDE.md) ·
[Honest client handshake](../proof/ideal-attestation/CLIENT-WIRE.md)

### Common adaptive host strategy

Fix any allowed host strategy and use it in both experiments. The host
already knows which calls it chose, including when it waits, reads or
stops. The comparison pairs its original random tape across the two
runs, preserving each experiment's prescribed law. Given the same
complete permitted view, own state and random choices, the strategy takes
the same next action in both runs. Its view includes any authorized
environment signals, clock readings and scheduling observations that it
actually received. The coupling grants no additional observation. A
common stop ends the comparison there. [Common installed host](../proof/padded-raw-common-simulator/README.md)

When the environment supplies a signal for the next decision, a typed cut
puts that actual authorized signal in the host view before the host acts.
The prepared input stays with the environment and execution step. The staged
and original ordered executions reach the same projected history and state
on each joint tape, including a host stop after the signal. A deployment
still has to establish the conditional laws at both cuts.
[Environment signal cut](../proof/padded-environment-signal-cut/README.md)

The raw signal adapter uses the original environment callback and raw host
view. It keeps the prepared input and reused held action inside the packet
driver, and emits a signal only at a fresh consultation. After an original
command appends a row, projection recovers its exact public observation and
addressed private deliveries. [Raw environment signal adapter](../proof/padded-raw-environment-signal/README.md)

An application bound can then range over every allowed strategy, with
each selected command treated as a decision at its reached history.
The proof needs no estimate of how often hosts choose different schedules.
System replies and observations still require a comparison under those
decisions. For example, when the host reads after 10 ms, getting a byte
in one arm and a pending result in the other is an observable difference.
The ideal arm must reproduce such replies from the information V2 permits,
or the proof must bound the probability of the first reached difference.
The same applies to an environment signal or private delivery that changes
the continuation. [Stopped observations and conditional returns](../proof/padded-wait-experiment/README.md)

The checked conditional comparison works with separate real and ideal
next-reply tables. For each supported paired history and each allowed
action, pair rows while preserving both conditional laws. With a common
table mass `N`, if at least `k_i` tickets agree at round `i`, the
probability of a first difference within the bounded horizon is at most
`1 − ∏ᵢ(k_i/N)`. Each counted ticket must give the same complete reply
and preserve the supported-state relation. An equal reply without a
supported successor contributes to the remaining allowance. A common
stop needs no further comparison. The bound also holds
after averaging over a common weighted population of initial states and
host tapes. The allowances come from system replies at reached histories.
[Conditional reply envelope](../proof/padded-common-host-envelope/README.md) · [Partial successor coverage](../proof/padded-supported-reply-envelope/README.md)

Weighted conditional laws may record different original ticket totals.
An exact integer refinement puts them on a common width while preserving
the probabilities of both complete reply and successor columns. The branch
sum can use the compact weights directly and yields the same credit count
as the uniform-ticket expansion. [Weighted conditional laws](../proof/padded-weighted-conditional-tickets/README.md)

The finite marginal check compares the normalized weight of every distinct
complete outcome in each original column and the corresponding joint
projection. This supplies agreement for every test of those outcomes once
both domains have been covered. [Pointwise marginal check](../proof/padded-pointwise-marginals/README.md)

A verified executable audit checks both columns of a single weighted joint
table by complete outcome key in linear passes. This supplies the exact
normalized marginal premise without expanding any tickets.
[Executable marginal audit](../proof/padded-checked-marginal-audit/README.md)

The branch certificate can retain more tickets when agreement varies between
successors at the same depth. For every allowed action, sum the certified
remaining tape counts of the rows that have equal complete replies and
supported successors. A cut may claim at most this sum for each action. A
common stop retains the full suffix. The weighted theorem uses the original
setup weights and passes the resulting retained mass to the same application
comparison. [Branch-specific reply bound](../proof/padded-branch-reply-envelope/README.md)

For fixed paired tables and a fixed support relation, the canonical reserve
uses the smallest allowed-action sum of supported successor reserves,
capped at the full remaining tape volume. The construction supplies the
branch certificate and dominates any other reserve satisfying the same
conditions. A finite scan is checked against the complete set of allowed
action sums. [Canonical branch reserves](../proof/padded-canonical-branch-reserve/README.md)

The compact action checker verifies the full width and computes retained
credit with one weighted pass. Together with complete marginal and action
coverage, its certified lower counts supply the original branch
certificate without expanding tickets.
[Compact branch certificate](../proof/padded-compact-branch-certificate/README.md)

The compact branch certificate can use the executable marginal audit
directly. The checked decoding joins each weighted outcome key to its
original complete reply and successor. Both projections retain their exact
conditional laws, and the branch reserve uses the conservative compact
counts. [Audited compact branch certificate](../proof/padded-audited-compact-branch/README.md)

The application inequality also accepts a certified discrepancy between
each exterior model's ballot rate and its original scored packet rate.
Each allowance uses that arm's original denominator. The signed bound
charges both allowances alongside the exterior losses and packet fee.
Exact packet rates recover the original inequality.
[Bounded packet rates](../proof/padded-bounded-packet-rate-gap/README.md)

When the exact journal cuts are certified on only part of a roster
attachment, the checker can charge each uncovered row its full original
weight. Both ballot rates retain the complete attachment denominator.
The application proof prices the resulting packet discrepancy and the
two exterior losses separately. The release calculator accepts an
independently supported uncovered-weight claim in either arm.
[Partial packet realization](../proof/padded-partial-packet-realization/README.md) · [Release pricing](../proof/padded-v2-release-pricing/README.md)

At a supported cut with one fixed complete packet reply and successor,
pairing the original tables by index preserves both laws and gives the same
continuation credit as every valid pairing. The bound can sum that credit
directly over the deployment's conditional rows. This shortcut still
requires equality of complete observations and supported successors.
[Deterministic packet-side pairing](../proof/padded-deterministic-reply-coupling/README.md)

Routine public actions can use a common reply rule with one proof that
applies whenever its conditions hold. A shared transport ticket must
project to the original complete reply and successor in each experiment.
Both columns keep their original multiplicities, including duplicates
and exceptional returns. A routine ticket still requires equal permitted
private replies, where applicable, and a supported successor pair.
[Routine reply certificate](../proof/padded-routine-reply-certificate/README.md)

For a timed poll, each arm keeps its own clock sample and return bracket.
The proof can use constraints on joint readiness when supported by evidence.
A ticket receives credit only if every supported timing case gives the
same complete reply and its reached successor qualifies. Unresolved cases
stay in the allowance and can make the numerical bound looser. A ticket
that qualifies by multiple arguments contributes its original weight once.
These checks preserve both conditional laws and use the existing permitted
observations for every allowed adaptive strategy. The joined checker uses
one table and applies timing brackets on the rows left after routine
certification. [Timing bracket comparison](../proof/padded-reply-bracket-agreement/README.md) · [Joined reply table](../proof/padded-mixed-reply-certificate/README.md)

A range of integer deadlines can use one conservative reserve per
half-open interval. Definite bracket answers stay constant across an
interval with no internal bracket endpoint. The proof still uses the
chosen action's original deadline, ticket columns, complete reply,
and successor history. Missing interval coverage gives zero credit
and leaves the action available. Source qualification still supplies
the original laws and the ticket and continuation bounds at the
concrete deadlines. [Checked deadline interval bound](../proof/padded-v2-deadline-interval-support/README.md)

For a deadline test on fixed traces, interval observations of the first
positive response read give both an upper bound and a guaranteed lower
bound. A positive lower bound comes with a single deadline or authorized
stop for each public view. The witness works for every assignment of
times consistent with the intervals. A signed stopped route can supply
one real observation, including a frozen prefix that never returned a
positive byte. Population weights and the ideal observations still enter
the calculation. [Verified interval test](../proof/padded-v2-first-positive-interval-bound/README.md) ·
[First-positive native observation](../proof/padded-native-first-positive-elapsed/README.md)

Three archived native x86 runs supply the first upstream response-header
receive through a replay of the recorded TCP calls. At that cut the same
observer stream holds the four header bytes and has forwarded none of the
response. The recorded observer projection supplies a complete one-poll
certificate for a replay of that run. The three headers agree byte for byte,
while their exposed clock samples differ. Applying the certificate to a
release requires the actual conditional law and successor correspondence.
[Native response-header certificate](../proof/padded-native-response-certificate/README.md)

## Fresh-attestation simulator and result

For each host A, the prefix simulator runs A on its usual public interface.
At each selected public port activation it moves the addressed command into
R(P) once and returns exactly R(P)'s public result to the caller. The ideal
honest wire client uses the same public handshake code and pre-prompt inputs
as the real client. For an adversary-owned client the peer remains A's client.
The simulator delegates genuine issuance and the matching handshake to the
protected resource. It needs neither a signing key nor honest application
input. A stop makes no extra call. A pending activation may stay pending.

The target compares **two executions**, each with its own marginal distribution.
For the proof, pair their joint setup, honest prelude coins, random tapes and
external scheduling inputs identically. Fix the observer's tape. Its next
action or stop now depends only on its history and fixed initial information.
Represent the protected registry, endpoint states, tape cursors, budgets and
pending calls in the transition state. A step ends at the next observable
cut, which may be a partial transfer, a pending observation, or a deadline.
Include all actual V1 public bytes, timing and access events in their original
order. A successful whole syscall cannot stand in for its observable prefixes.

The checked induction compares direct dispatch with the executable public
forwarder. At every finite cut both have the same history, protected successor
state and dispatch count. This includes the state that retains the matching
responder. The equality holds pointwise on the common randomness, so integrating
over the joint law gives **zero additional distinguishing advantage for the
shared-resource handshake**. A fresh challenge can be answered with the
ordinary issuer success probability in each arm, including any genuine
rejections. The proof assumes no numerical availability rate.
[Forwarder and every-cut theorem](../proof/shared-responder-v2/forward.rs)

For finite weighted trials the equality of masses is also machine-checked.
A trial jointly selects the scheduler, initial state and tapes, fuel, and a
common terminal test. The test can run a continuation on the retained state.
There is no independence assumption between the selections. With positive
total weight, dividing the two equal masses by that weight gives equal
probabilities. For other common probability laws the pointwise result applies
to measurable tests by integration. [Weighted handoff theorem](../proof/shared-responder-v2/law.rs)

For at most n activations the simulator makes at most n public calls, one per
actual dispatch, including failures. In the oracle machine it adds constant
control work per activation when passing command and reply handles. Reading
or copying bytes in an implementation is charged to its actual byte and time
budget. Both arms charge the underlying epochs, retransfers, signing, checking
and Noise operations. Forwarding is an internal wiring operation at the common
public port. An added proxy, clock delay or address trace visible only in
one arm requires a correspondence proof or a discrepancy term.

In the measured source prefix, each provisioned epoch consumes at most one
challenge and invokes the evidence provider at most once, after constructing
the responder. With an epoch budget of e, the simulator therefore induces at
most e such provider calls, including calls that fail. Platform-internal work
inside a provider call still belongs to the platform budget. [Service start](../tee/boundary/src/server.rs)

## Application target and deployment obligations

Use V1's real/ideal inequality with Real and Ideal both parameterized by R(P).
The zero term applies up to the prelude cut from a common initial state, or at
a later activation reached with matched joint state. Earlier application
differences can affect later challenges, scheduling and device state. They
remain charged in the whole-run bound. The comparison carries the protected
successor into the continuation without revealing it to the simulator.
[Continuation and composition conditions](../proof/ideal-attestation/CONTINUATION.md)

### Interleaved handshake and application traffic

A finite execution may switch between an addressed responder operation and an
application operation at every step. The environment can react to all prior
public observations and its private client deliveries. The host sees the public
history and the signal the environment chooses to send. The ideal simulator
can observe public handshake replies. Its application code receives only its own
state, coins, public action and the functionality's permitted release. The
protected registry stays inside the functionality. [Experiment and interfaces](../proof/shared-responder-v2/interleaved.rs)

For an honest session, an application strategy may use the [prompt acceptance
bit](#prompt-acceptance) once its addressed completion cut is reached. The
first request attempt can then use the disclosed decision. Its packet contents,
write timing and partial returns still require their own correspondence.

For any final Boolean test, let W be the positive common ticket mass. Let L and
R be the masses of the first charged event in the real-to-packet and
ideal-to-packet comparisons, respectively. A charge occurs on the first
application step with a different public observation or addressed private
delivery, or when a reached handshake fails its comparison of protected states.
The comparison is specific to the reached command. Passing it must guarantee
equal public replies and private connection notifications. The proof checks
the next command against the actual successor states. If the comparison
detects exactly the differences in these replies, the charged mass equals
the mass of differing histories. A hidden change can be repaired or remain
confined to another epoch. The checked example also shows why an address-only
comparison fails if a private notification depends on shared state. [Charge definition and proof](../proof/shared-responder-v2/interleaved.rs) · [Readiness example](../proof/shared-responder-v2/interleaved_examples.rs)

The absolute difference in acceptance probabilities is at most
**(L + ε + R) / W**, where ε is a single packet-game allowance in tickets.
For each fixed admissible host and environment policy, the two couplings
must reproduce the real and ideal trial laws induced by those policies
and the common middle setup on their respective projections. The draws
retain the original setup, private inputs, and random tape laws for both
policies. A common draw fixes the measured registry, observer, local state,
tapes and counters. Each arm initializes its own private challenger state
from the same hidden seed. Equal ticket totals alone are insufficient. The two middle
arms run the same routing logic and keep one packet challenge bit throughout
each run. The proof covers stopping at any finite cut. [Whole-run theorem](../proof/shared-responder-v2/interleaved_game.rs)

The two outer comparisons may use different setup weights, conditional
ticket counts and horizons. Let their total masses be `A` and `B` and
their retained masses be `S` and `T`. If their intermediate vote rates
equal the corresponding original packet-game vote rates, the checked
composition bounds the whole-run gap by
`Q/(dM) + (A − S)/A + (B − T)/B`. Here `M` is the packet roster mass,
`d` is the price precision and `Q` is the fee from the same stopped packet
test. Matching the intermediate votes uses their exact rates across all
three laws. [Two outer comparisons and the packet bound](../proof/padded-host-envelope-composition/README.md)
The packet roster bridge derives those equal rates from certificates at
reached packet cuts and the original positive roster weights. Each modeled
cut accounts for the original machine steps through the next observable reply
or terminal test. The proof uses the same stopped driver and roster to compute
the worker fee. [Packet roster bridge](../proof/padded-packet-roster-bridge/README.md)

The release calculator accepts explicit resource-scoped primitive ceilings
or qualified reached-mass ceilings for the original worker roster. It uses
the original precision and branch weights and computes the conditional gap
with exact rational arithmetic. The inputs must carry the complete tester
limits and qualified deployment and primitive evidence.
[Resource-scoped worker and branch pricing](../proof/padded-v2-release-pricing/README.md)

The evidence replay verifies an independently pinned pricing request and
the exact bytes of every referenced workload, tester, primitive, reach and
branch input before calculating the bound. The receipt keeps the
arithmetic result conditional on independent qualification of those premises.
[Pinned pricing evidence replay](../proof/padded-v2-pricing-evidence/README.md)

The causal guide follows the original packet driver's selected command
through internal steps that preserve the raw history. The first new raw row
supplies the action's actual signal, public observation, private deliveries
and successor. A complete projected transcript follows when the schedule
matches those original commands and stop cuts. Qualification still has to
establish that correspondence for the native schedule, including pending
operations and signals at their actual cuts.
[Causal packet guide](../proof/padded-causal-packet-guide/README.md)

An authorized auxiliary observation can be recorded without advancing the
original packet cursor or spending packet fuel. The projection preserves
the raw packet rows and exact packet state at a stop after such an event.
An augmented terminal test still needs a correspondence to the original
tester on that reached prefix. [Auxiliary packet cuts](../proof/padded-auxiliary-packet-cuts/README.md)

The weighted auxiliary join uses the original packet fuel and both original
challenge orientations. It applies when the reached raw driver has stopped
or exhausted its fuel and the augmented test agrees with the original
scorer. At that boundary it derives the original normalized packet scores
and composes them with the two branch reserves.
[Auxiliary roster application bound](../proof/padded-auxiliary-roster-application/README.md)

The scored auxiliary driver handles stops at its visible boundaries by
scoring the authorized typed history directly. An auxiliary event spends
one local machine step and leaves the packet projection and packet step
count unchanged. The original worker fee theorem applies to this exact
driver at its augmented fuel under its stated qualification. Raw selections
still need compatibility with the original raw observer, and a native
observation inside a held raw operation needs its own correspondence.
[Scored auxiliary driver](../proof/padded-auxiliary-scored-driver/README.md)

The weighted scored join uses the full typed test for both original roster
orientations and runs the same auxiliary-scored driver at the same augmented
fuel for both packet rates and the worker fee. Its two application
comparisons retain their own branch reserves. Covered outer cuts must
produce the actual typed row and stop at the scored machine boundary.
[Weighted scored application](../proof/padded-auxiliary-scored-application/README.md)

The generic weighted endpoint accepts a typed driver with an exact cut
certificate for the reached machine steps, journal append, and stopped
vote. It derives both weighted packet marginals and uses the same driver's
fee in the application comparison. A paced observation must correspond to
its own authorized outer action and complete reply.
[Generic scored application](../proof/padded-generic-scored-application/README.md)

At a reached raw boundary, the per-cut adapter feeds the typed host's
choice into the original raw transition using the authorized public view
and actual environment signal. It preserves the original prepared input
and held decision and checks the exact next scored step. A full session
must install the appropriate choice at every reached boundary and account
for its decision work. [Typed choice feed-through](../proof/padded-typed-raw-choice/README.md)

The session driver installs that typed choice at each eligible fresh packet
boundary. A held turn retains its stored raw decision and can use the
licensed pacing interface. The typed journal determines the terminal vote,
and the fee theorem prices this exact driver at its total machine fuel.
Native signal availability and the reached observable cuts still require
correspondence. [Whole-session typed driver](../proof/padded-session-typed-driver/README.md)

The whole-session application theorem constructs its cut guide from the
actual session driver and checks the first typed journal append. The guide
preserves its action, complete reply, and exact fuel. Both packet orientations
and the worker fee use the same scored session.
[Whole-session application bound](../proof/padded-session-typed-application/README.md)

The fixed-tape scored bounds can be averaged over the common original host
tape law even when their conditional ballot denominators vary. Each tape
keeps its original weight in both arms. The resulting bound is the original
weighted average of the per-tape allowances.
[Randomized host tape mixture](../proof/padded-scored-host-tape-mixture/README.md)

For the timing-aware application, each positive tape now runs the exact
timed tester with that tape and the shared policy and test. Both exterior
arms attribute all positive starts to it. Their allowances are averaged
with the original tape weights, including when conditional denominators
differ between arms or tapes.
[Timing-aware host mixture](../proof/padded-timing-aware-host-mixture/README.md)

A paced driver can stop or consume a licensed auxiliary observation at a
qualified held packet cut. An observation leaves the held operation and its
exact next raw command intact. A stop evaluates the typed history there.
The authorized view determines when the host can make these decisions.
Correspondence to native cuts and qualification of the exact paced tester
remain premises. [Held observations and stops](../proof/padded-held-scored-observations/README.md)

An explicit pending notice at a held cut needs a source permit for the
reached invocation. Its typed reply spends one local unit of fuel and
preserves the stored packet decision and state. The outer history records
that notice at its own licensed action and visible boundary.
[Explicit pending invocation](../proof/padded-explicit-pending-session/README.md)

The weighted theorem for that pending driver requires the matching hold and
source permit at the starting cursor of each outer pending action. Both
positive-weight arms use the exact first journal return and the same scored
driver and fuel qualification. A deployed pending action still needs its
authorized visible boundary. [Weighted pending application](../proof/padded-pending-typed-application/README.md)

The weighted theorem for a pending physical receive initializes the
outstanding slot empty and uses the exact native scored driver in both
packet orientations. Both exterior models use its first journal cuts
and the same outer policy. The worker price uses the same driver's
total fuel and terminal test.
[Weighted physical pending application](../proof/padded-native-pending-application/README.md)

The joined branch proof constructs each packet start and conditional table
from the original roster row and its challenge orientation. It carries the
row's channels through the actual causal driver so both packet ballot rates
come from the stopped roster. These rates, both branch reserves and the
original worker fee enter one signed application bound.
[Causal branch application bound](../proof/padded-causal-branch-application/README.md)

The executable router uses the existing packet scheduler. A forwarded request
consumes one submission even on silence. Local refusals and feedback consume
none. A handshake invokes only the measured port. The accounting proof
recovers the ordered wire calls with their addresses, per-channel caps, unique
lanes and the remaining prefix of the challenger's private word stack. A tape
as long as the run horizon covers every possible submission. Shorter tapes
use the sealed port's specified zero on exhaustion. [Concrete routing and budgets](../proof/shared-responder-v2/scheduled.rs)

Applying ε requires an efficient driver for the selected Noise game. The V2
issued-key game below generates the measured offer and starts both Noise roles
in one context. The application driver must reproduce each real or ideal
observation while preserving the joint law of the issuer, device failures and timing. The packet experiment
must account for every operation this requires. The two application
couplings must also reproduce the actual encrypted continuation and private
result delivery for the selected binaries and establish L and R. The software
fixture uses a deterministic test provider and a separate fixed-bit packet
port. It supplies no estimate of these three allowances. [Packet-game correspondence](../proof/ideal-attestation/middle_packet_reduction.md#remaining-correspondence)

### Issued offers and Noise traffic in one computational game

A CryptoVerif 2.13 game uses one provisioned issuer with private state across
all contexts. An admitted challenge spends the current public cursor. The game
samples a responder scalar, computes its public key, and binds that key to the
challenge and fixed deployment. It gives the resulting digest and fresh issuer
coins to the private issuance step. Both acceptance and refusal install the next
issuer state. On acceptance, the framed offer carries the public key, deployment
profile and returned document. The Noise responder consumes the original scalar
and computed prologue. Its first submitted peer packet spends its one attempt,
even if authentication subsequently fails. Other epochs can remain active.
[Issuer process](../proof/shared-responder-v2/issued_process.cv.in) · [Setup and interpretation](../proof/shared-responder-v2/issued_setup.cv.in)

One challenge bit selects original or length-generated traffic throughout the
run. CryptoVerif proves bit secrecy, injective authentication of traffic
accepted in each direction and injective origin of the framed ciphertext-digest
receipt, under the NK game's primitive assumptions. A second replay places
erasable events at the table updates, published packets and key uses. Seven
correspondences hold with zero additional probability cost, including single
consumption of an issuer state, registration of the offered public key,
one responder claim per epoch, and use of the split keys at nonce zero. The
record contains all four symbolic bounds and their transitive time definitions,
including issuer costs. [Computational and correspondence evidence](../proof/shared-responder-v2/issued-game-evidence.json)

The Rust proof follows the actual offer fields and measured input through the
dispatcher. On a returned channel, the offer contains the four deployment
fields and negotiated limits. Its evidence is issued for the hash of the wire
challenge, advertised key and deployment identity with the protocol's domain
separation. The proof uses the responder's private scalar in processing the
first flight and its newly generated 32-byte ephemeral in writing the second. The resulting
HKDF outputs supply the retained receive and send directions, in order. The
real service's encrypted event also carries the originating handshake transport.
The normalized, macro-expanded Rust bodies of the Noise, handshake and server
modules match the production source. [Source witnesses](../proof/shared-responder-v2/issued_split.rs.in) · [Offer and wire relation](../proof/shared-responder-v2/issued_record.rs.in) · [Source replay](../proof/shared-responder-v2/issued-keys-evidence.json)

The game assumes efficient issuer operations, separate fresh issuer and Noise
randomness, and abstract implementations of the hash, offer encoding, group and
packet primitives. The source theorem uses the provider's issuance relation.
A release must identify the concrete interpretations and conditional failure
laws for its measured provider. In particular, the binding uses a deterministic
digest in this game. The source uses SHA-256 both there and inside Noise, so
the reduction must justify that joint interpretation. The game exposes cursor
labels and proof-only traffic configuration to a reduction. Its non-partner
branch also releases the split keys. A V2 driver must keep that interface private, assign connections to
the right epochs, and reproduce the host and client views at each stopping
point. The normalized dispatcher below routes both interfaces to the owner of the issued key.
The outer application still needs to project its public and protected observations into those calls. Instantiating the whole-run bound requires both guessing
orientations, resource assignments for this process and the outer coupling costs. [Whole-run theorem](../proof/shared-responder-v2/interleaved_game.rs) · [Partner admission](../proof/noise-packets/protected_handoff.md)

The finite application theorem now uses the new secrecy expression directly.
Its 67 nonnegative terms refer to 10 resource counts and 59 distinct
primitive-bound or reciprocal-cardinality inputs. For total trial weight
`W > 0`, let `N/D` be the resulting upper rational assignment. Verus derives
`e = min(W, floor(W × N/D))`. The difference between real and ideal acceptance
probabilities is bounded by `(L + e + R) / W`, where `L` and `R` count the
first charged differences on the two outer comparisons. The theorem requires
both signed reductions for the same adaptive driver and the two exact trial
laws. The receipt retains all 59 time definitions across the four queries,
including the issuer operations. Release-specific values remain open. [Application theorem](../proof/shared-responder-v2/issued_application.rs.in) · [Arithmetic replay](../proof/shared-responder-v2/issued-bound-evidence.json)

### Recognizing a request on its issued context

The honest responder’s receive operation returns silence on both success and
failure. The driver can nevertheless decide when to authorize a protected
response using its own earlier submissions. It records the two complete
48-byte handshake packets and the ciphertext published by the identified
client attempt. On the first receive in that context it looks for a unique
first-flight owner, that owner’s successful finish on the responder’s second
flight, and that owner’s earlier publication of the submitted ciphertext.
The comparison uses the prefix ending immediately before the receive. A
later attempt that repeats the first flight cannot revoke an earlier decision.
The driver retains the decision for the protected caller. [Executable relay and provenance proof](../proof/shared-responder-v2/wire_origin.rs)

CryptoVerif checks this lookup against the same issued-key game. Five exact
correspondences identify the handshake on the client’s publication, equate the
directional keys for matching flights, and establish decryption of the
published ciphertext in both directions. Two injective correspondences bound
successful opens without an earlier send of the same epoch, both flight
components, ciphertext and selected plaintext. A separate query bounds two
distinct initiators publishing an identical first flight in one epoch by
`4 × (#c_config_initiator)² × Pcoll1rand(Z_t)`. Each bound covers the whole
execution. The receipt includes the full symbolic expressions and their time
definitions. [Game and negative controls](../proof/shared-responder-v2/check_wire_origin_game.py) · [CryptoVerif result](../proof/shared-responder-v2/wire-origin-game-evidence.json)

The Verus proof takes the actual submitted call log, identifies the cut and
proves that a protected receive is fresh on its lane. Under a faithful mapping
of those public records to game events, a recognized publication opens. A
genuine open missed by the lookup requires either missing send origin or two
distinct owners of the same first flight. The finite-law proof charges each
event at most once per run. If both fixed arms have weight `W`, their combined
mismatch probability (the sum in fixed-arm units) is at most twice the sum of
the two fair-bit event bounds. This covers authentication. An open can still
be rejected by the application’s record, length or identifier checks.
[Prefix and weighted-law proof](../proof/shared-responder-v2/wire_origin_law.rs)

One dispatcher owns the scheduler, the issuer cursor and the single underlying
game. A tagged issuance refusal advances the cursor, while a silent input
leaves it in place. Each admitted setup sends one context query. With epoch
cap `E` and attempt cap `C`, total submissions are at most
`1 + 4E + 4C'`, where `C' = 0` when `E = 0` and `C' = C` otherwise.
This accounts for silent receives and open concurrent epochs. The submitted
tuple carries the genesis cursor or the preceding responder replica, both
components of each peer flight, and nonce zero on each application message.
Verus proves a one-to-one correspondence, in order, between the relay’s calls
and the lower port’s submitted addresses and fields. Every address fits the
game’s replication limits. The checker reads the nine input signatures and
their replication order from the issued process. It relates the seven traffic
counts and three replication limits to the ten positions used by the
application bound. These are query bounds. The reduction still needs its
runtime and primitive-cost bounds. [Input adapter](../proof/shared-responder-v2/issued_inputs.rs) · [Schema check](../proof/shared-responder-v2/issued_input_schema.py)

### From game replies to host writes

The dispatcher checks replies against the submitted operation and replica.
For an issued offer it checks the cursor, framed challenge echo and offer
encoding. For a flight it checks the same public point and 16-byte tag in
both representations. For a transport send it checks nonce zero, the tag
length overhead and the framed ciphertext. The receipt carries a framed
32-byte digest. A silent call has its own result. An unexpected reply stops
the dispatcher before it can submit another call or credit an honest owner.
The history theorem relates each submitted call and accepted wire frame to
the same position in the raw reply log. It also identifies every delivery to
the protected sink. [Reply decoder](../proof/shared-responder-v2/issued_outputs.rs) · [History and write theorem](../proof/shared-responder-v2/issued_public.rs)

The host writer emits the service’s four-byte header and payload and attempts
a flush. On the external branch, the second-flight writer retains the epoch,
both flights and the game’s two released keys. Its one-use continuation
requires a complete 52-byte write, a successful flush and the matching
epoch. The dispatcher below owns the protected sink. Connecting the byte
interpretation and the sink’s isolation to a running system remains a premise.

The same 14 schedules made 180 calls at each of three interfaces with the
selected Snow primitives and a test issuer. They covered overlapping
contexts, both traffic choices, duplicate flights, receipts and an external
peer. The external peer exchanged traffic using the directional keys from
the test game. The suite also exercised 270 host write and flush combinations,
106 external second-flight cut and flush combinations, and six terminal
fault schedules. [Native fixtures](../proof/shared-responder-v2/wire_origin_vectors.rs) · [Verus and native results](../proof/shared-responder-v2/wire-origin-evidence.json)

### A registered external peer on an issued session

The protected driver takes the challenge and calls the dispatcher’s ordinary
issuance operation. It preserves the public reply even when the offer cannot
support a registered session. For a usable offer it records the precise raw
exchange, checks the negotiated limits and configuration digest, and computes
the session binding from the challenge, offered public key and four deployment
fields using the service’s domain-separated hash inputs. The certificate and
approval policy have their own proof obligations. [Issued epoch and session binding](../proof/shared-responder-v2/issued_epoch.rs.in)

A registered external peer consumes that epoch and a successful second-flight
flush for its context. On a complete request it uses the game’s receive key.
A response writer exists exactly when the wire length and response record fit
the continuation, the grant matches the owner, attempt, session, both flights
and incoming ciphertext, and opening authenticates the grant’s request.
The writer seals the private grant’s response under the game’s send key.
The existing receipt reader accepts the digest of that ciphertext after a
successful response flush. The run dispatcher below supplies both protected outputs. A registered
grant is still required. Relating enrollment and the timing of its private
operation to the ideal functionality remains open. [Continuation proof](../proof/shared-responder-v2/issued_external.rs.in) · [Registered grant](../proof/noise-packets/external_grant.rs)

The 21 native cases use an enrolled software peer, its test service’s emitted
offer and a synthetic cryptographic provider. They include a completed private
response and receipt, mismatched challenges, deployments and owners, invalid
configuration, silence, partial writes and failed flushes. The separate Snow
tests above cover the directional keys with the selected protocol primitives.
[Registered-peer fixture](../proof/shared-responder-v2/issued_external_vectors.rs) · [Verification receipt](../proof/shared-responder-v2/issued-external-evidence.json)

### An unregistered peer using the public model

A second continuation handles an external client that has no registered
grant. It uses the public weights available in the experiment. The issued
offer must match all four configured deployment fields and the producer’s
16,392-byte request-body and 61,440-byte response-body limits. The selected
model’s digest must equal the model field. These checks happen on the
offer returned by the issuance call. The continuation retains that exact
model until it handles the request. [Profile and continuation](../proof/shared-responder-v2/issued_model.rs.in)

After the matching second-flight flush, the continuation authenticates the
incoming request under the returned receive key. Each reached cancellation
poll consumes one authorized decision, with at most 2,304 polls on a
returned answer. A missing decision withholds the response. For the same
authenticated request, model, buffer shape and response status, any
permitted completion gives the same response record and sealed ciphertext.
This relates the public-model computation to the ideal answer once both
executions have been shown to reach that status. The poll schedule, the
cause of withholding and the timing of each observation still need that
correspondence. [Scheduled model operations](../proof/noise-packets/scheduled_external.md)

The ordinary Rust replay checked the 1,192,099,840-byte Qwen3 checkpoint
against SHA-256 before use. Both the verified specialization and the
original producer with a stateful callback ran ten request and receipt
cases, including cancellation after a decoder step. Eight additional cases
checked profile mismatches, the wrong epoch, a protected handshake,
truncation and failed flush. The transport fixture checked key direction
and nonce using test tags. The inference proof uses its recorded native
floating-point premise and tokenizer standard-library contracts.
[Local replay and checkpoint identity](../proof/shared-responder-v2/issued-model-evidence.json) · [Fixture](../proof/shared-responder-v2/issued_model_vectors.rs)

### Routing overlapping sessions in one run

The protected dispatcher owns one issued-game relay and one private inbox.
It stores a usable offer under the context that actually issued it. When an
external second flight arrives, the dispatcher takes the matching offer
and the two directional keys from that call. Its proof identifies the earlier
offer and the later flight in one ordered history. It proves each context has
at most one live offer and the number of stored slots stays within the
relay’s epoch budget. The history is erased from the executable. [Run invariant and transfer](../proof/shared-responder-v2/run_route.rs.in) · [Private inbox](../proof/shared-responder-v2/run_inbox.rs.in)

The resulting writer owns that pair while other sessions advance. After the
entire 52-byte frame and a successful flush, the protected caller can select
a registered owner or the public model. The former must supply the matching
grant to answer. The latter requires the deployment, immutable model and
limits validated when this run issued the offer. An ineligible offer still
allows the returned flight to be written. A failed or partial flush withholds
the application continuation. The grants, choice of destination and timing
of the ideal operations still need to be related to the actual application
schedule. A terminal game fault stops new submissions. Accounting for the
host’s observations of previously returned writers at that cut belongs to
the outer comparison. [Application routes](../proof/shared-responder-v2/run_custody.rs)

The native replay completed a public-model handshake before an earlier
registered handshake, interleaved their writes with a third issuance and a
duplicate call, and checked both encrypted responses and receipts. A second
test started two runs at context zero with identical public transcripts and
different split keys. Each response used its own run’s keys. Other cases
covered the wrong registered owner, a model-policy mismatch, an unusable
configuration, short and failed writes or flushes, a protected flight,
silence and a malformed reply. The controls check that an incorrect slot
lookup, a dropped offer, an ignored flush failure and a discarded registered
peer each break the proof. Rust also rejects attempts to extract the relay or
pending key material, reuse a flushed writer or implement another protected
route outside the crate. The fixtures use test transport primitives and the
pinned public Qwen3 weights. [Native schedules](../proof/shared-responder-v2/run_custody_vectors.rs) · [Verification receipt](../proof/shared-responder-v2/run-custody-evidence.json)

### Honest client approval before the first flight

The V2 client driver executes the selected client's offer parsing,
configuration hash, evidence verification and policy checks on the bytes
presented by the peer. It calls the same provider to construct an initiator
for the approved key and binding. A policy rejection or failed constructor
makes no initiator query. The protected driver retains the prepared state
until the first call for that attempt. The game supplies the packet and owns
the cryptographic continuation. [Client and game handoff](../proof/shared-responder-v2/approved_first.rs) · [Selected client](../tee/boundary/src/client.rs)

The driver matches the client’s challenge and the 172 offer bytes carrying
the format, key, deployment and limits against earlier issued contexts in
the same run. The client independently authenticates its evidence, so a
different valid document can identify the same Noise parameters. Exactly
one matching context permits enrollment, subject to the existing attempt
budget. An accepted offer with zero or multiple matches has an explicit
outcome. Its frequency still needs a bound when comparing to the deployed
client. A later duplicate cannot change an earlier decision. The proof ties
the addressed query and every returned first-flight packet to the earlier
approval and issuance. Equal client and service hash interpretations give
the same bound Noise session. [Origin lookup](../proof/shared-responder-v2/approval_book.rs) · [Attempt and context correspondence](../proof/shared-responder-v2/approved_schedule.rs.in)

The native comparison used the ordinary client, the selected Noise primitives,
deterministic test randomness and a software evidence provider. Two clients
approved offers in one order and initiated in reverse order. The first
flights agreed byte for byte with the ordinary client, and both server
channels opened its encrypted requests. The replay also covered an alternate
evidence envelope, missing and duplicate origins, budget exhaustion, local
construction failure, silence, a malformed game packet and twelve rejections
by the client’s checks. The release comparison still needs bounds for unmatched
and ambiguous origins and an interpretation of the live certificate and entropy
providers. [Native schedules](../proof/shared-responder-v2/approved_first_vectors.rs) · [Verification receipt](../proof/shared-responder-v2/approved-first-evidence.json)

### The honest client’s handshake stream

The client writes its challenge, reads an offer, writes the approved first
flight and reads the peer’s second flight. A complete handshake has ten
I/O calls. The source proof describes the request, bytes and return value
of every completed call in `effects::connect`, including each early return.
A failed write can expose the whole frame. A short second flight consumes
its declared body and ends with a protocol error. A failed first-flight
flush ends with an I/O error before the client asks to read the second
header. The checker compares the macro-expanded Rust bodies of `connect` and
the client’s `finish` after erasing the proof annotations.
[Source-call theorem](../proof/shared-responder-v2/connect_calls.rs.in) · [Erasure check](../proof/shared-responder-v2/check_connect_calls.py)

The stream proof replays each of those calls when the admission, first
flight and final Noise decision agree. Its entry, transfer and return
lemmas allow a pause before any byte, between arbitrary fragments, or
after the last byte while the call is still pending. A socket keeps its
own policy, nonce and delivered offer. Once admitted, it can ask the
game for a first flight only on its assigned attempt. A successful
connection requires a later `Ok` finish reply on that same attempt and
context for the 48 bytes read by the socket. Steps on a different socket
preserve its pending state. [Stream refinement](../proof/shared-responder-v2/stream_projection.rs) · [Socket and game queries](../proof/shared-responder-v2/client_stream.rs)

The local replay blocked the ordinary Rust client at each of 373 I/O
observations in a successful handshake. The driver agreed on each call,
byte and return, and on the error class across 359 interrupted returns.
Twelve further cases covered malformed lengths, rejected policy, setup
failure and an invalid final tag. A second client finished while the
first was blocked in its first-flight flush, even after another matching
offer was issued. These runs used the selected Noise implementation,
deterministic coins and software evidence. The probability of disagreement
at admission or a game query and the mapping from these application-byte calls to production
observations remain open. [Native comparison](../proof/shared-responder-v2/client_stream_vectors.rs) · [Verification receipt](../proof/shared-responder-v2/client-stream-evidence.json)

### From an approved request to private delivery

A successful ordinary `effects::request` makes eight application I/O calls. It
writes the request frame’s header and ciphertext, flushes them, reads the
response header and ciphertext, then writes the receipt header and digest and
flushes them. The source theorem identifies the outgoing plaintext as the
submitted ID and body in their canonical envelope. The incoming Noise state
has the established session and transcript. It opens the response ciphertext
to the returned record, which carries the same ID and a valid status. The
receipt is SHA-256 of that ciphertext. Every error return has a corresponding
call history, including partial transfers and a failed flush after both writes
succeeded. The checker compares the erased `effects::request` body with the
ordinary source. The Nitro adapter supplies an eight-byte zero ID and copies
the authenticated prefix into its private response object on success. The CLI
checks the status separately before writing the body to its output descriptor.
[Client adapter](../tee/nitro/src/protocol.rs) · [CLI output](../tee/nitro/src/bin/client.rs) · [Source theorem](../proof/shared-responder-v2/request_calls.rs.in) · [Erasure check](../proof/shared-responder-v2/check_request_calls.py)

The V2 dispatcher installs a private port when it opens a client socket. A
connected socket takes one submission from that port and sends it to the
issued game on its approved attempt. The protected responder must have
flushed the second flight finished by that client. Its receive query must
identify the owner of the submitted ciphertext. The responder then invokes
the handler on that request and uses the service’s response encoder. The
client requires its own request flush, the matching response ciphertext, a
valid private response record, and the game’s matching receipt digest. Only
the final receipt flush enables the private callback. The callback can run
once and appends the record to the port installed for that socket. The port
contract models private submission and delivery. Distinct operating-system
destinations require a corresponding registration or descriptor argument.
A server flush can still return after the callback. [Dispatcher and completion rule](../proof/shared-responder-v2/application_steps.rs.in) · [Records and writes](../proof/shared-responder-v2/owned_records.rs)

For the selected Qwen3 producer, the constructor checks the public BF16 file’s
length and digest before constructing the decoder. Admission also checks the
checkpoint against the authenticated deployment. For every completed private
delivery, the proof ties the exact returned bytes to the producer’s permitted
response for that checkpoint, buffer shape and request. It uses the producer’s
existing native floating-point and cancellation interface assumptions.
[Checkpoint and delivery theorem](../proof/shared-responder-v2/selected_producer.rs)

The local comparison uses two concurrent sockets with different private IDs,
seeded Noise keys and an instrumented private handler. For each fixed packet
bit it compares both clients’ public frames to an independent ordinary client
and service. For the synthetic bit the reference endpoints use the canonical
zero ID and equal-length synthetic records. Both comparisons check each
private result against the ordinary execution on the original input.
The tests include an exchanged response, all eight ordinary call failures,
and a failed server flush after client completion. A separate run loads the
selected checkpoint and exercises one-token inference, malformed input,
cancellation and a different approved model digest. [Native comparison](../proof/shared-responder-v2/owned_application_vectors.rs) · [Replay receipt](../proof/shared-responder-v2/owned-application-evidence.json)

### Delivering the honest return to the existing private account

The private adapter obtains a client account from the ideal ledger's actual connection registrar. It submits the body to that account and installs the accepted submission as the V2 client's private port. The submission supplies the same private ID and bytes to both paths. The ledger stays available to other accounts while this client waits. [Private account and client port](../proof/shared-responder-v2/borrowed_ideal_receipt.rs)

A completion attempt checks the actual V2 receipt writer for that socket. An early, failed or repeated attempt leaves the other ledger untouched. After a successful client flush, the adapter takes the account held by that socket and invokes the existing ideal delivery operation. It records each side's returned value privately. The ideal account returns a record exactly when its grant still matches and its row has released. At this cut, a difference can be attributed to an unavailable ideal record, an authenticated record that fails the ideal completion check, or different record bytes. The server's receipt can still be pending. This adapter consumes its held account on that one comparison, including when the ideal record is unavailable. A later delivery on that arm requires preserving the account and scheduling another private call. [Ideal delivery](../proof/ideal-attestation/joint_port_delivery.rs) · [Verification receipt](../proof/shared-responder-v2/private-ideal-port-evidence.json)

The retry-capable adapter keeps the submitted account after an empty ideal return. Each private round can invoke the client receipt, poll the ideal account, do both, or pause. A successful ideal poll consumes the account once. A completed client receipt records its result independently. Either side can finish first. If only one delivers in a round, that difference remains observable even when both ultimately return identical bytes. The proof compares the client's ordered returns both with the ideal account's actual returns and with the records its ledger authorizes. An authenticated return can still fail that authorization. Applying the result to a run requires identifying the socket and ledger supplied to these calls and accounting for observations between them. [Private retry proof](../proof/shared-responder-v2/retry_private_port.rs) · [Combined verification](../proof/shared-responder-v2/joint-private-retry-evidence.json)

This construction covers an ID already available when the older ledger admits the connection and a private submission accepted before the V2 port is installed. V2 also permits the caller to choose the ID at a later submission. Covering that case requires a private registrar that binds the ID at submission, or a proof that postponing the older admission preserves all earlier observations. Both experiments must also associate their actual handshake addresses with this grant and reach their private delivery at the scheduled cut. Memory, time and lifetime costs of the protected copies remain part of that comparison.

The selected ARM64 CLI uses eight zero bytes as its request ID and authenticates the connection before reading the prompt. The delayed-input adapter gives the client a private recipient when it opens its socket. It can then obtain an actual ideal account for that socket's authenticated attempt, context and negotiated limits. The ideal registrar assigns its own seat at admission. Two simultaneously authenticated sockets have distinct grant addresses even when their request IDs match. [Selected ARM64 request handoff](../proof/model-decoder/client_transport_handoff.md) · [Delayed private recipient](../proof/shared-responder-v2/late_private_port.rs)

The handshake proof follows the selected resident from its first flight through the responder's reply to registration, preserving its history across other sessions' activity. If both experiments enrolled the same responder key and binding and transferred the same two flights, the ideal ledger's connection event contains exactly the session and the two messages recorded by the V2 socket. Its returned seat belongs to that grant. Establishing these joint enrollment and delivery conditions across the two experiments' schedules remains part of the application proof. [Handshake and recipient theorem](../proof/shared-responder-v2/private_handshake_origin.rs)

The adapter keeps a prompt pending until the private read returns. A returned error or a body above the negotiated limit prevents V2 publication. On an accepted submission the old ledger records the bytes on the original grant, and the V2 request carries the bytes and zero ID for its own socket. Each side can submit or attempt delivery separately after registration. This adapter initiates old registration only when V2 is authenticated. An earlier independently available old account, a private read still in progress, and the timing of private and public observations need separate coverage. The combined graph checks 3,241 Verus bodies in 23 crates. The qualification directly rechecked 1,197 bodies in the six affected crates and rejected eight deliberate source changes. [Qualification receipt](../proof/shared-responder-v2/late-private-recipient-evidence.json)

An ordinary Rust replay opened sockets 0 and 1, then authenticated socket 1 first. The old registrar assigned it seat 0. While that socket awaited its prompt, socket 0 obtained seat 1 and published its request. The two clients used opposite orders of old and V2 submission. With shared fixture keys and binding, the test compared both pairs of handshake messages and the complete addressed request ciphertext on each old writer and V2 socket. It ended at request publication. [Two-registrar replay](../proof/shared-responder-v2/delayed-prompt/late_vector.rs.in) · [Native receipt](../proof/shared-responder-v2/delayed-prompt/late-recipient-evidence.json)

A local Unix-stream replay exercised the CLI prompt and output path from both the archived client revision and the revised ARM64 client's source. Socket 1 authenticated first and waited with part of its prompt available. Socket 0 then authenticated, sent its request and received its own marked response before socket 1 resumed. Each connection used a separate Snow handshake. Interrupted reads, invalid UTF-8, an oversized prompt, a read error after partial input, and an invalid token count exercised the input gate. An empty prompt at EOF completed successfully. The fixture checks frames, decoded requests and each client's stdout. It uses a local test evidence verifier and a deterministic response handler. [Native test](../proof/shared-responder-v2/delayed-prompt/prompt_ports.rs.in) · [Source revisions and replay receipt](../proof/shared-responder-v2/delayed-prompt/evidence.json)

### Comparing private returns when either client can finish first

The original experiment can now call its own connection registrar, obtain an account and submit a private input even before V2 opens a socket. Each arm has a separate CLI reader. A scheduled poll consumes input only if the local endpoint is ready. For a returned CLI read the proof follows the bounded stdin reader and UTF-8 check. It accepts an empty prompt at EOF and every permitted token count from 1 through 256. It connects each encoded body to the receiving account or socket. A local comparison used fresh Noise connections for 274 cases and checked each requested read size, each source return and the exact accepted bytes. [Original account](../proof/shared-responder-v2/independent_private.rs) · [Concrete reader](../proof/shared-responder-v2/cli_input.rs) · [Caller in both arms](../proof/shared-responder-v2/cli_private_trial.rs) · [274-case receipt](../proof/shared-responder-v2/delayed-prompt/cli-input-evidence.json)

The selected reader also has a proof at the entry and return of each stdin read. Before the call it knows which prompt bytes this client has already received and how much of its 16,385-byte buffer remains. An interrupted read retries at the same offset. A short read advances by the returned count. EOF, a full buffer, and an input error have distinct terminal histories. A read that stays blocked has the earlier prefix and an outstanding call, with no new private result. For a returned prompt the corresponding caller obtains the encoded body or rejection from its own reader's history. The per-read proof state is private. It assigns no elapsed time to a blocked call and supplies no host observation. [Selected loop and history proof](../proof/shared-responder-v2/prompt_read_cuts.rs.in) · [3,267-body qualification](../proof/shared-responder-v2/prompt-read-cuts-evidence.json) · [Ordinary CLI replay](../proof/shared-responder-v2/delayed-prompt/prompt-read-native-evidence.json)

At a private delivery round the V2 side invokes its own client receipt and the original side polls its retained account. The round records which calls ran, whether each returned, the addressed recipient and its record bytes. The proof compares both the actual original return and the return authorized by the ideal ledger. For any finite sequence of these recorded rounds, an observer can stop after any round. A first difference requires a discrepancy in readiness, destination or bytes under the selected comparison. The schedule here is fixed, and the only public observation in this theorem is the empty one. The full experiment must provide the public traffic, any visible connection or closure, the observer's adaptive decisions, and the probability of reaching each difference. [First private difference](../proof/shared-responder-v2/independent_private_rounds.rs) · [3,260-body verification receipt](../proof/shared-responder-v2/independent-private-trial-evidence.json)

The native integration exercises both completion orders. In one run the original received its own result before V2 opened a socket. In the other, V2 authenticated its response, checked the receipt on the service, and completed before original admission. Early and repeated polls checked that each recipient got its record exactly once. A third schedule held two V2 sockets open and unauthenticated throughout an original client's request and return. The original path ends at private delivery after its own receipt flush. The fixtures use deterministic handlers with distinct inputs and results. [Opposite orders](../proof/shared-responder-v2/independent_orders.rs.in) · [Paired receipt](../proof/shared-responder-v2/independent-orders-evidence.json) · [Original-only receipt](../proof/shared-responder-v2/original-vector-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_private_ideal_port.py > /tmp/private-ideal-port.json
cmp /tmp/private-ideal-port.json proof/shared-responder-v2/private-ideal-port-evidence.json
python3 -B proof/shared-responder-v2/check_joint_private_retry.py > /tmp/joint-private-retry.json
cmp /tmp/joint-private-retry.json proof/shared-responder-v2/joint-private-retry-evidence.json
python3 -B proof/shared-responder-v2/delayed-prompt/check_prompt_port.py > /tmp/delayed-prompt.json
cmp /tmp/delayed-prompt.json proof/shared-responder-v2/delayed-prompt/evidence.json
python3 -B proof/shared-responder-v2/check_late_private_recipient.py > /tmp/late-recipient.json
cmp /tmp/late-recipient.json proof/shared-responder-v2/late-private-recipient-evidence.json
work=$(mktemp -d)
python3 -B proof/shared-responder-v2/delayed-prompt/check_late_vector.py --work "$work/vector" > "$work/receipt.json"
cmp "$work/receipt.json" proof/shared-responder-v2/delayed-prompt/late-recipient-evidence.json
python3 -B proof/shared-responder-v2/check_independent_private_trial.py > "$work/trial.json"
cmp "$work/trial.json" proof/shared-responder-v2/independent-private-trial-evidence.json
python3 -B proof/shared-responder-v2/delayed-prompt/cli_input_vectors.py --work "$work/inputs" > "$work/inputs.json"
cmp "$work/inputs.json" proof/shared-responder-v2/delayed-prompt/cli-input-evidence.json
python3 -B proof/shared-responder-v2/check_independent_orders.py --work "$work/orders" > "$work/orders.json"
cmp "$work/orders.json" proof/shared-responder-v2/independent-orders-evidence.json
python3 -B proof/shared-responder-v2/check_original_vector.py --work "$work/original" > "$work/original.json"
cmp "$work/original.json" proof/shared-responder-v2/original-vector-evidence.json
python3 -B proof/shared-responder-v2/check_prompt_read_cuts.py > "$work/read-cuts.json"
cmp "$work/read-cuts.json" proof/shared-responder-v2/prompt-read-cuts-evidence.json
python3 -B proof/shared-responder-v2/delayed-prompt/check_prompt_read_cut_vectors.py > "$work/read-vector.json"
cmp "$work/read-vector.json" proof/shared-responder-v2/delayed-prompt/prompt-read-native-evidence.json
```

### Observing receipt writes and private delivery in one round

A client writes a four-byte length and a 32-byte digest before it flushes its receipt. In both experiments the host callback gets the public stream label and the operation. For a write it also gets the offered length. After the callback returns, the public trace includes the result class and the bytes actually transferred. An interrupted write preserves the existing prefix. A fatal write or flush error leaves earlier bytes visible. The ideal ledger can use a different internal row for that client. Its lookup stays inside the protected call. Applying the comparison to a deployment requires binding the supplied public label to the actual connection. [Receipt writers](../proof/shared-responder-v2/mixed_receipt.rs)

On the original side, the protected finish call identifies the addressed receive operation that installed its receipt. It records the response ciphertext supplied to that operation and the digest the port returned. On V2 the authenticated client computes its own digest. This first comparison takes the attempt, endpoint, original receive context and equal response ciphertexts as premises. Their 36-byte frames then agree exactly when the original port returned the digest V2 computed. The proof can compare the two frames before any write. A different byte becomes visible to the host when a writer transfers it. [Receipt origin](../proof/shared-responder-v2/receipt_origin.rs)

Each recorded round can run either addressed writer and poll either private recipient. An observer can stop at a matched prefix or use the preceding history to choose its next call. On a covered round a different public write or flush is counted first. If the public observations agree, a private difference identifies a delivery observed on only one side under the selected polls, different recipients, or different record bytes. A common host-return rule can use the previous public history, the environment's signal, the public address, the operation and, for a write, the offered length. If the selected call or return differs from the recorded execution, the comparison stops at that boundary. Covering all reachable choices, measuring timing and access effects, and assigning probability to the resulting histories remain whole-experiment obligations. [Stopped observer](../proof/shared-responder-v2/mixed_observer.rs) · [Verification receipt](../proof/shared-responder-v2/mixed-receipt-evidence.json)

A successful ordinary Rust run used public socket 1 and original private slot 0. Both clients supplied the same prompt and received the same response ciphertext. Each host recorded the four-byte write, the 32-byte write and the flush on public socket 1. The two services accepted their receipts, and each client received its own result. The test used local Noise sessions, matching fixture coins and a fixed response handler. The replay checks that its eight affected source trees match the formal verification record. [Matched receipt replay](../proof/shared-responder-v2/matched_receipts.rs.in) · [Native receipt](../proof/shared-responder-v2/matched-receipts-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_mixed_receipt.py > /tmp/mixed-receipt.json
cmp /tmp/mixed-receipt.json proof/shared-responder-v2/mixed-receipt-evidence.json
python3 -B proof/shared-responder-v2/check_matched_receipts.py > /tmp/matched-receipts.json
cmp /tmp/matched-receipts.json proof/shared-responder-v2/matched-receipts-evidence.json
```

### Binding an original receipt to the authenticated socket

Opening a V2 client returns its public socket label. Independently, an accepted original registrar call gives a private account and service capability their own row. The protected dispatcher retains the row and reads the resident channel's public key, binding and two Noise messages. The caller can later request a receipt operation using the socket handle and the registered owner. The registrar supplies the private row used to execute it. [Dispatcher](../proof/shared-responder-v2/authenticated_receipt_route.rs)

Before either writer or private poll runs, the dispatcher checks the live receiver named by the grant and the live socket named by the handle. Their attempt and context, approved request and response limits, responder key, binding and both handshake messages must agree with the registered identity. A successful dispatch identifies the two handshake calls in the socket's history. Within one V2 application state, at most one socket can match that identity because each enrolled attempt belongs to a single socket. A missing match leaves the hosts, endpoints and recorded observations unchanged. [Verification record](../proof/shared-responder-v2/authenticated-receipt-route-evidence.json)

The public label is local to one application. Across deployments, the argument still needs a mapping from the OS connection to the modeled socket, the joint law for enrollment and delivered messages, and a cost for the protected comparison. Commands issued before both sides authenticate, including independent progress by one side, must be covered by the complete scheduler. The protected match is evidence for comparing the two experiments. A proposed simulator must justify when it can take each action using its own permitted inputs.

An ordinary Rust run registered the two original accounts before it opened the V2 sockets. It then authenticated public socket 1 before socket 0. The pairs `(public socket, private row)` were `(1, 0)` and `(0, 1)`. The clients submitted different prompts through local Noise sessions. Both copies of each service accepted that client's receipt, and each private recipient got the distinct answer for its prompt. A separate SHA-256 calculation checked each receipt against its own ciphertext. [Two-client fixture](../proof/shared-responder-v2/authenticated_route_sessions.rs.in) · [Native verification record](../proof/shared-responder-v2/authenticated-route-sessions.json)

In a local hardware run of the revised ARM64 client, a Linux observer checked ownership of the same TCP endpoint before forwarding the signed offer, the second Noise message and the encrypted response. The received 32-byte receipt matched the digest of the response ciphertext. The service ran in an x86-64 development enclave. [Hardware observation and replay](../proof/v2-arm64/README.md#receipt-on-the-authenticated-client-connection)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_authenticated_receipt_route.py > /tmp/receipt-route.json
cmp /tmp/receipt-route.json proof/shared-responder-v2/authenticated-receipt-route-evidence.json
python3 -B proof/shared-responder-v2/check_authenticated_route_sessions.py > /tmp/receipt-clients.json
cmp /tmp/receipt-clients.json proof/shared-responder-v2/authenticated-route-sessions.json
```

### From the submitted order to the installed receipt

When the V2 client submits a request, its order retains the public socket, the approved model and limits, the responder key and binding, and the positions of both Noise flights in the call history. Every application step preserves that association while the order is active, including steps on other sockets. The two entries at those positions still contain the packets used by this connection. [Active order and handshake](../proof/shared-responder-v2/active_order_handshake.rs.in)

In the original experiment, the registrar grant identifies the row on which the client finishes receiving its response. The receive call uses the context enrolled for that attempt. Its input is the ciphertext from that row's read buffer and its returned digest supplies the newly installed receipt. The finish can run before or after the V2 client receives its response. It produces an erased record of the original call only when a receipt is installed. [Original receive and grant](../proof/shared-responder-v2/finish_registered_receipt.rs.in)

For a matching authenticated V2 socket with an active order and a pending receipt, the proof relates that original record to the order's two handshake packets and the ciphertext the V2 client actually received. The four-byte headers agree. The 36-byte frames agree exactly when the original receive call returned the V2 provider's digest of the V2 ciphertext. Applying this to every scheduled exchange still requires relating the ciphertext deliveries, instantiating the original receive port and accounting for stops before either receipt exists. [Receipt comparison](../proof/shared-responder-v2/joined_receipt_identity.rs.in) · [Formal verification record](../proof/shared-responder-v2/registered-receipt-identity-evidence.json)

An ordinary Rust replay uses two authenticated connections with different prompts and answers. The original client installs its receipt first on one connection and second on the other. Both services accept each connection's receipt, each private recipient gets its own answer, and an independent SHA-256 calculation checks the ciphertext for each connection. [Native replay](../proof/shared-responder-v2/check_registered_receipt_sessions.py) · [Replay record](../proof/shared-responder-v2/registered-receipt-sessions.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_registered_receipt_identity.py > /tmp/registered-receipt.json
cmp /tmp/registered-receipt.json proof/shared-responder-v2/registered-receipt-identity-evidence.json
python3 -B proof/shared-responder-v2/check_registered_receipt_sessions.py > /tmp/registered-clients.json
cmp /tmp/registered-clients.json proof/shared-responder-v2/registered-receipt-sessions.json
```

### The issued game's receive call and the registered receipt

CryptoVerif proves that every issued receipt has an earlier successful initiator receive with the same handshake, directional keys, counter, ciphertext and plaintext. The receive uses counter zero and empty associated data. The bytes sent on the receipt channel are the game's framing of its digest of exactly that ciphertext. The correspondence holds in the random-bit game and both fixed-bit games. The game declares the digest and framing functions on arbitrary bitstrings. For the application comparison the byte interpretation selects SHA-256 and a four-byte big-endian length. [CryptoVerif query and verdict](../proof/shared-responder-v2/receipt-game-term-evidence.json) · [Byte interpretation](../proof/shared-responder-v2/receipt_game_term.rs.in)

The original registered finish supplies the actual receive key, ciphertext and result. A qualification call reads the completed ciphertext, runs the ordinary finish, then reads the digest installed in the writer. It computes the selected provider's digest on those ciphertext bytes and records whether the two digests agree. Both outcomes keep the original result. The key stays in the proof. A successful installation also certifies that the registered receiver opened a response with the right request ID and allowed size. Given that opening, the original installed frame agrees with the interpreted game's output exactly when the addressed counter cell was unused and the measured digests agree. The extra reads, copy and hash belong to qualification and carry a cost if used during a run. [Registered receive](../proof/shared-responder-v2/provider_receipt_route.rs.in) · [Game and application comparison](../proof/shared-responder-v2/registered_game_receipt.rs.in)

For an active V2 order with a receipt, the proof identifies the completed header and body reads and the actual game-port submission for those bytes. The port journal contains the counter-zero call on that session and its raw 36-byte reply. No other observed receive used that counter cell. Applying this to the game's private table also requires its initial state and coverage of any calls outside the journal. [Address and prior use in the game-port journal](../proof/shared-responder-v2/receipt_game_history.rs.in)

At that observation, the receipt writer exposes only the portion transferred by a successful write. Through the four-byte header its bytes agree with the installed original frame even if the digests differ. When the received bodies and measured digests agree, every transferred portion of the V2 receipt equals the corresponding portion of that original frame. Relating delivery and callback timing on both live sockets remains a whole-run obligation. [Combined verification record](../proof/shared-responder-v2/registered-receipt-law-evidence.json)

In the ordinary Rust replay, the original Snow game invokes the checked receipt calculation immediately after its addressed channel returns from opening the ciphertext. The observer stops fresh runs at 0, 2, 4, 11, 18, 25, 32 and 36 transferred bytes. It compares each observed prefix and checks both private polls before the flush. In a further run, two clients finish in opposite orders across the experiments, both receipts pass and the distinct answers reach the intended recipients. [Partial writes and polls](../proof/shared-responder-v2/check_receipt_law_sessions.py) · [Native verification record](../proof/shared-responder-v2/receipt-law-sessions.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_registered_receipt_law.py > /tmp/registered-law.json
cmp /tmp/registered-law.json proof/shared-responder-v2/registered-receipt-law-evidence.json
python3 -B proof/shared-responder-v2/check_receipt_law_sessions.py > /tmp/receipt-law-clients.json
cmp /tmp/receipt-law-clients.json proof/shared-responder-v2/receipt-law-sessions.json
```

### When each experiment spends its receive counter

The original scheduler charges each application-port invocation to the slot it actually called. The registered finish retains the complete scheduler history through the receive that installed the receipt. A prior initiator receive on that same attempt would already have spent its only call. The bound includes silent returns and calls interleaved with other clients. On V2 the corresponding evidence comes from the raw port journal at the acknowledgment. [Original scheduler bound](../proof/shared-responder-v2/original_ledger_budget.rs.in) · [V2 port journal](../proof/shared-responder-v2/receipt_game_history.rs.in)

The issued game's receive table is empty immediately after startup. A successful lookup refers to an earlier completed insertion at that table address and counter. Every insertion uses counter zero and originates from an initiator or responder receive. Their table addresses are disjoint because the role forms part of the address. This describes the game process. Applying it to a running service requires showing that the journal covers every call that can reach the corresponding table entry. [CryptoVerif table inventory](../proof/shared-responder-v2/receipt-cell-inventory.json)

For each journal independently, the proof starts with a chosen value of the counter cell and updates it on each submitted receive. The addressed counter-zero call spends the cell before decryption, including when decryption fails. Calls on other cells preserve it. At every prefix of a history containing the observed installation, the cell retains its initial value until the addressed submission, then stays spent. The original and V2 submissions can occur at different times. With an initially empty cell, the issued rule on the original receiver's key and ciphertext produces the recorded original frame exactly when the independently computed digest agrees. If V2 received those same ciphertext bytes, its raw reply equals the output of that issued rule. [Counter update](../proof/shared-responder-v2/receipt_cell_fold.rs.in) · [Comparison at independently reached calls](../proof/shared-responder-v2/scheduled_game_receipt.rs.in) · [Verification record](../proof/shared-responder-v2/registered-receipt-history-evidence.json)

At an authenticated dispatch, each public return is present exactly when the host selected that writer and it had a write or flush ready to call. This condition also covers a partially transferred receipt and a zero-length pending write. If only one selected writer is ready, the public observations differ as soon as it returns.

A local replay stopped after the original installed its receipt while V2 was still waiting, then exercised the reverse order on another run. Both hosts were asked to write and both private clients were polled. In each case only the ready writer transferred the first two header bytes. Neither poll returned a private answer. The test also repeated the eight partial-write stops and the complete two-client exchange. Assigning probabilities to these observations still requires a law for each scheduler, including delivery of the corresponding ciphertext and all externally issued calls. [Stop fixture](../proof/shared-responder-v2/first_receipt_stop.rs.in) · [Native record](../proof/shared-responder-v2/first-receipt-stops.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_registered_receipt_history.py > /tmp/receipt-history.json
cmp /tmp/receipt-history.json proof/shared-responder-v2/registered-receipt-history-evidence.json
python3 -B proof/shared-responder-v2/check_first_receipt_stops.py > /tmp/first-receipt-stops.json
cmp /tmp/first-receipt-stops.json proof/shared-responder-v2/first-receipt-stops.json
```

### Scheduling receipts from each experiment’s own history

While the original driver owns the scheduler, it allocates a public client label for each successful attempt enrollment it handles. It retains the attempt and context through private registration, so registration can complete in a different order. V2 uses the public label allocated when its client socket opens. Each driver can poll a missing or waiting endpoint. Its inputs are its own state, a host, a public enable signal and an optional private recipient. Its public write and private poll may address different clients. [Original enrollment and dispatch](../proof/shared-responder-v2/original_recipient.rs) · [V2 dispatch](../proof/shared-responder-v2/v2_recipient.rs)

The checked policy initially selects the first configured label. Once its own writer reports a successful flush on that label it selects the second. A disabled signal suppresses the wire operation and still permits an independently addressed private poll. The executable policy keeps one bit of history. Verus proves that bit equals the presence of a successful first-label flush in the public returns so far. Each driver records its actual writer return, including silence, and performs at most one write or flush callback in a round. The private delivery goes to the selected private recipient. An observer that compares the two returned histories can reuse the earlier first-difference theorem on rounds whose enabled actions address the same public label. The strict replay checked all 94 bodies in the three affected crates within a graph of 3,375 verified bodies. [Online policy](../proof/shared-responder-v2/online_receipt_policy.rs.in) · [Independent drivers](../proof/shared-responder-v2/online_receipt_driver.rs) · [Observer correspondence](../proof/shared-responder-v2/independent_returned_rows.rs) · [Verification record](../proof/shared-responder-v2/independent-receipt-evidence.json)

The local software test runs two Snow sessions in each experiment with common deterministic inputs, a test evidence provider and distinct fixture answers. It completes one experiment before constructing the other, then repeats in the opposite order. The original admits public labels 1 and 0 in that order. Both receipt writers put the right bytes on labels 0 and 1, even though those labels map to original private rows 1 and 0. Both experiments withhold each answer after all 36 bytes have transferred and a flush is still pending. After the first flush, the public policy can address client 1 while the private environment collects client 0’s answer. The test compares handshake flights, requests, responses, receipts and opened answer records after both executions finish. [Fixture](../proof/shared-responder-v2/independent_schedule_sessions.rs.in) · [Native result](../proof/shared-responder-v2/independent-schedule-sessions.json)

The proof covers returned receipt operations under this particular policy. A full application theorem still needs all allowed adaptive choices and stops, including observations during a pending operating-system call. It also needs the connection between operating-system socket allocation and original enrollment, the joint laws for runtime delivery and timing, and a bound on the first observable difference across the entire exchange.

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_independent_receipt.py > /tmp/independent-receipt.json
cmp /tmp/independent-receipt.json proof/shared-responder-v2/independent-receipt-evidence.json
python3 -B proof/shared-responder-v2/check_independent_schedule_sessions.py > /tmp/independent-schedule-sessions.json
cmp /tmp/independent-schedule-sessions.json proof/shared-responder-v2/independent-schedule-sessions.json
```

### Adaptive receipt policies and stopped observations

Both returned receipt drivers accept an executable public policy. On each round the policy selects a socket or an idle action from its own previously returned public history and the current public byte string. Its write and flush rules receive the actual offer from the selected writer. A write observation includes the addressed socket, offered length, return class and transferred bytes. A flush observation records success or failure. The private environment may select a different recipient. The drivers update the public history once with the normalized result of the actual operation. The verification covers implementations of the policy contract under fixed strategy coins. The strict check verified 111 bodies across the two affected crates in a graph of 3,408. Each implementation’s execution time and memory costs still need to fit the experiment’s budget. [Policy and history implementation](../proof/shared-responder-v2/receipt_policy.rs) · [Independent drivers](../proof/shared-responder-v2/generic_receipt_driver.rs)

An environment can select the next signal and private recipient from the public and private results it has already seen. Each verified driver call extends only its own experiment’s trace. At a common prefix both arms select the same signal, private recipient and public writer when given the same environment and policy laws. A first public difference requires different actual writer states, such as a different offered suffix or a writer ready in only one arm. A first private difference follows equal public returns and records the different private observations. The proof identifies a stop selected from the history, a budget stop, and exhaustion of the evidence before the next selected action. [First difference and stopping rules](../proof/shared-responder-v2/general_receipt_observer.rs)

For a finite weighted population of paired runs, the stopped observer’s success probabilities in the two arms differ by at most the combined probability of three disjoint events. These are a first public difference, a first private difference, or a common prefix where the next selected return lacks evidence. The last event allows either continuation to produce either test result. Each side uses its own history and stopping point. When both runs reached their required stops, the missing-evidence charge is zero. This bound applies to the supplied population and its two projections. Applying it to a released application requires a coupling with the deployment’s actual marginal laws and bounds on the mass of the charged events. [Finite weighted bound](../proof/shared-responder-v2/receipt_schedule_bound.rs) · [Proof record](../proof/shared-responder-v2/general-receipt-evidence.json)

The software replay exercises two independently constructed Snow clients in each experiment under a shared rule. It retries an interrupted write, uses actual header bytes to select a stop, checks a pause after all 36 receipt bytes, and compares full public and private results. This layer observes the framed writer’s returned operations. The selected binary’s system calls, kernel buffering and clock observations require their own correspondence. [Executable replay](../proof/shared-responder-v2/check_general_schedule_sessions.py) · [Native result](../proof/shared-responder-v2/general-schedule-sessions.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_general_receipt.py > /tmp/general-receipt.json
cmp /tmp/general-receipt.json proof/shared-responder-v2/general-receipt-evidence.json
python3 -B proof/shared-responder-v2/check_general_schedule_sessions.py > /tmp/general-sessions.json
cmp /tmp/general-sessions.json proof/shared-responder-v2/general-schedule-sessions.json
```

### Receipt sends on the selected ARM64 clients

The original selected ARM64 client and the revised development client write a four-byte length followed by a 32-byte digest. Each positive Linux `sendto` return advances through the offered suffix. An interrupted call retries that suffix. Zero or another checked errno ends the writer with an I/O error. On both binaries the final successful body write reaches six instructions that set the success result, restore registers and return. Their TCP specialization issues **no flush syscall**. A CPU stop is possible between that last write and the return. The native result assumes the checked buffers, TLS state, ordinary syscall returns and uninterrupted execution of each instruction segment. [ELF identities, instructions and replay](../proof/receipt-native-cuts/README.md)

The physical receipt drivers implement that distinction on the original registered connection and on the V2 socket. A public wire action can invoke at most one send and records only its returned prefix. Local completion requires the genuine writer to be ready and adds no policy callback or network observation. A separate private action can then deliver the record. The arbitrary public policy and stopped-observer bound apply to these per-arm histories. The original source-level flush model remains available for transports whose flush is externally observable. [Per-arm source transitions](../proof/shared-responder-v2/receipt_tcp_projection.rs) · [Policy and trace projection](../proof/shared-responder-v2/tcp_receipt_policy.rs) · [Qualification record](../proof/shared-responder-v2/tcp-receipt-projection-evidence.json)

A peer may already have received some bytes while a sending syscall is outstanding. The pending-cut proof accounts for earlier accepted bytes on the same ordered stream. Suppose the sender had accepted `p` bytes before the call, the current authenticated offer has length `n`, and the peer has observed a prefix of length `r`. If the observed bytes match the prior stream followed by the offer, and this call is the only possible source of additional bytes up to the cut, then the compatible accepted counts range from `max(0, r − p)` through `n`. The proof identifies the exact attributable prefix and constrains the eventual writer return when one exists. A read-only source offer establishes eligibility. Establishing that an actual thread reached or remained in the syscall needs execution evidence. The retained development capture records the relay receiving 4 header bytes and 32 digest bytes. It gives no client syscall-entry timestamp. [Peer-prefix proof](../proof/shared-responder-v2/tcp_receipt_cut.rs) · [Relay observations](../proof/receipt-native-cuts/observer.json)

The source graph verifies 3,432 bodies across 27 crates. The local two-client replay runs each arm first in turn. Each completed receipt uses nine returned send calls, including two interruptions. Both services accept the full receipt before the client retires its local continuation. With the same 13 public rounds, a private poll before retirement returns no record and a poll after retirement returns one. [Local test](../proof/shared-responder-v2/check_tcp_receipt_sessions.py) · [Test record](../proof/shared-responder-v2/tcp-receipt-sessions.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_tcp_receipt_projection.py > /tmp/tcp-receipt-projection.json
cmp /tmp/tcp-receipt-projection.json proof/shared-responder-v2/tcp-receipt-projection-evidence.json
python3 -B proof/shared-responder-v2/check_tcp_receipt_sessions.py > /tmp/tcp-receipt-sessions.json
cmp /tmp/tcp-receipt-sessions.json proof/shared-responder-v2/tcp-receipt-sessions.json
```

### Choosing the size at the response submission

The honest application first runs the protected handler. It then submits a response record to the packet game and, on an accepted ciphertext, installs the frame writer. A simulator that uses this game must commit to a record length at the submission. A later observed header can check that choice. It cannot supply a choice for the submission that produced it. The two service binaries also have a checked plaintext copy whose completed footprint determines the size. That copy takes place inside encryption. Its usefulness at a later network cut does not establish that the ideal responder was given the size before the game call. [Actual response operation](../proof/shared-responder-v2/response_cut.rs.in) · [Service copy and its timing premises](../proof/response-seal-footprint/README.md)

The revised comparison accepts a separate decision for each socket and activation. The caller constructs it from the earlier public history before invoking the response operation. This implementation can therefore use the preceding request write. The split operation below also admits decisions based on an observation delivered during the handler. On a declined decision the committed application makes no game call at that activation. The real application can still run its handler and submit the true record. For activations routed through one continuously retained recorder, it records the first such uncovered submission in erased proof state. On a chosen size, the committed application caps it at the negotiated limit and submits the ordinary dummy record. Its request publication and the order on other sockets keep their original provenance. The game can also refuse a call. These outcomes have different costs and do not by themselves determine what the host saw. [Choice and real call](../proof/shared-responder-v2/causal_sizing.rs) · [Committed call](../proof/shared-responder-v2/committed_response_cut.rs.in) · [First uncovered submission](../proof/shared-responder-v2/first_missing.rs.in)

One concrete rule uses a complete four-byte request header returned on the addressed socket. A request ciphertext length from 25 through 32 or from 16,418 through 61,465 rules out a valid inference envelope. For the selected producer, a published response to such a request has an empty body, a ten-byte plaintext and a 26-byte ciphertext. The stock ARM64 client encodes ordinary requests within the inclusive range 33 through 16,417, where this rule declines. A fragmented header or a decision for a different numeric socket label also leaves the size unresolved. The proof requires the observation to belong to the same execution, order and connection and to reach the policy before the decision. The runtime label alone establishes none of those facts. In a comparison that uses a dummy request, transferring the conclusion to the honest producer additionally requires agreement with the honest request length. [Public rule and source provenance](../proof/shared-responder-v2/public_request_sizing.rs) · [Selected producer](../proof/shared-responder-v2/selected_size.rs.in) · [Selected client's request encoding](../proof/public-allocation-header/README.md)

At this earlier deadline, consider two equally likely honest choices within each weighted pair. Count a pair in overlap mass `B` when both real runs publish different ciphertext lengths and the same addressed size decision and cap apply. At least one of those lengths goes unmatched, including when the committed run withholds its publication. For positive total pair weight `M`, the fraction of unmatched publications is at least `B / (2M)`. This bound evaluates the chosen strategy. A deployment must supply the actual paired law, the presence or absence of each publication at the cut, and the observations available to the policy. A bound that applies to every strategy also needs the appropriate overlap of their available public information. A mismatch internal to the packet construction can have no effect on a stopped observer. The proof gives no deployed distinguishing probability. [Reached publications and weighted bound](../proof/shared-responder-v2/response_submission_bound.rs)

A single-socket source experiment fixed two five-byte prompts and a two-token budget. On fresh fixture runs, `hello` returned `Hello!` with 32 ciphertext bytes, and `Paris` returned `Paris is` with 34. Both had identical public handshake prefixes, 17 noncancelling polls, one completion and a checked receipt. Both qualify under the original private-choice header test for this finite source workload. Establishing the distinguishing gap still needs the ideal distribution through the response decision, including the earlier encrypted request and any permitted timing or access observations. [Same-socket menus and evidence](../proof/response-header-choice/private-pair/README.md)

The local Rust replay uses two authenticated sockets, the selected model and separate source and committed applications. Each test starts with a public request-size prediction selected for that case and checks the returned request headers for agreement. On the CLI-format one-token prompt `hello`, the request ciphertext was 38 bytes. The public rule declined. The source still submitted a response, delivered five body bytes to the addressed client and completed its receipt. The committed side made zero response submissions and delivered no answer at that cut. On the lower-level one-byte request, both sides selected an empty body, sent a 30-byte framed response, completed the 36-byte receipt and delivered the same private status. These two cases illustrate the rule's coverage with matching request lengths. A production probability bound still needs the actual request-size strategy, probability law and continuation. [Local experiment](../proof/shared-responder-v2/check_causal_response_sessions.py) · [Execution record](../proof/shared-responder-v2/causal-response-sessions.json)

The integrated graph verifies 3,660 bodies across 28 crates, including 236 in the real application and 210 in the committed application. The checker also compiles both executable paths with ordinary Rust. [Verification record](../proof/shared-responder-v2/causal-response-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_causal_response.py > /tmp/causal-response.json
cmp /tmp/causal-response.json proof/shared-responder-v2/causal-response-evidence.json
python3 -B proof/shared-responder-v2/check_causal_response_sessions.py > /tmp/causal-response-sessions.json
cmp /tmp/causal-response-sessions.json proof/shared-responder-v2/causal-response-sessions.json
```

### Choosing after the handler returns and before the game call

Both application drivers can run the selected handler once and keep its result on the authenticated socket while other sockets advance. The protected application owns that result in each test arm. The simulator’s decision receives only its allowed observation. A release must implement the protected preparation with its authorized private functionality and account for its timing and cost. Preparation adds no game call, response writer or private delivery. Reads, writes, transfer returns and early completion polls preserve the saved order, grant and record. An enabled submission consumes that socket’s saved result once. A disabled submission leaves the result available in both arms. When the public rule declines, the committed driver keeps its result. The real driver may still submit it. An enabled attempt can consume it even if the game refuses the operation. The real driver records a missing decision at the first actual response submission for which its continuously held recorder has no public choice. [Preparation and retained order](../proof/shared-responder-v2/response_preparation.rs.in) · [Preservation across application calls](../proof/shared-responder-v2/stage_pending_custody.py) · [Submission on a chosen size](../proof/shared-responder-v2/submit_prepared_causal.rs.in)

There is a timely size rule for some ordinary CLI requests. A registered observer follows one worker on the addressed connection, matching the poll entry and return by ordinal. If the fixed scheduling interface delivers its cancellation outcome before submission and that callback supplied the selected handler’s decision, the private response is cancelled with zero body bytes. Its plaintext has 10 bytes. A successful publication produces a 26-byte ciphertext. An attributed poll error also suffices when the public interface discloses only the result class. A positive count alone leaves the size unresolved. Registering a worker or half-closing a connection by itself gives no cancellation witness. Whether the fixed interface binds the physical worker and delivers either observation to the policy in time in each experiment remains an assumption. [Public decision and same-call proof](../proof/shared-responder-v2/handoff_poll.rs) · [Selected callback on both ARM64 services](../proof/model-decoder/cancellation_poll_evidence.json)

The observer can request response bytes on one socket and poll a private recipient independently. It records the requested address and byte count, the bytes that application step returned, the chosen private recipient and any private record delivered. When the real writer is at the start of its header and its counterpart still holds a private result on the same socket, equal requests for one through four bytes produce different byte returns. A zero-byte request can leave the two observations identical. With two installed headers and equal returned prefix lengths, the first unequal byte is determined by the two ciphertext lengths. For a finite joint law with the actual stopped histories of both experiments as its marginals, any binary observer of these records has an acceptance difference bounded by the combined weight of first public differences, first private differences after equal public observations, and unmatched remaining samples, divided by the total weight. The bound requires one continuously retained journal per run and positive total weight. The observed commands count too. Choosing different poll addresses can separate two histories even when both polls return empty. Deployment must establish how the observer chooses and sees these calls, when a real write becomes observable, and the probability of the resulting stopped histories. [Returned response and private poll](../proof/shared-responder-v2/response_cut_observer.rs) · [Stopped-observer bound](../proof/shared-responder-v2/response_observation_bound.rs)

In the local test, each application handled two CLI requests with all-zero IDs on distinct sockets. Both had a 38-byte request ciphertext. Before submission, both handlers had returned, neither header was available, and neither client had received a result. The ordinary Linux service callback polled a local Unix socket pair. With the cancelled worker’s outcome disclosed in time and an explicit five-byte fixture choice for the successful `hello` response, the split execution reproduced the synchronous frames, receipts and private records. With no preset size for `hello`, the committed application delivered only the cancelled result. With only the positive poll result class and the preset for `hello`, it delivered only the successful result. The real application delivered both in each schedule. The test exercises the callback and model locally. The integrated graph contains 3,739 verified bodies across 28 crates, including 272 in the real application and 253 in the committed application. The checker also rejected changes that consumed a response when disabled or replaced the selected body size. A release still needs a public sizing strategy for ordinary completions and evidence about its own observer. [Local two-socket test](../proof/shared-responder-v2/check_response_handoff_sessions.py) · [Execution record](../proof/shared-responder-v2/response-handoff-sessions.json) · [Integrated proof record](../proof/shared-responder-v2/response-handoff-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_response_handoff.py > /tmp/response-handoff.json
cmp /tmp/response-handoff.json proof/shared-responder-v2/response-handoff-evidence.json
python3 -B proof/shared-responder-v2/check_response_handoff_sessions.py > /tmp/response-handoff-sessions.json
cmp /tmp/response-handoff-sessions.json proof/shared-responder-v2/response-handoff-sessions.json
```

### What a public response-size profile can predict

At a given decision time, the simulator can choose a size from a public reference profile for that addressed history. Each reference row contains a returned prefix of a four-byte response header and a weight. The selector scores each legal length by the weight of the prefixes it would match, chooses a highest-scoring length, and converts it to the body size supplied to the game. It has no access to the current private result. An empty reference, an unsupported response cap or an overflowing weight sum yields a missing decision. The ordinary tests include a three-byte prefix shared by every candidate length in a group. With six such observations, three full headers for a 31-byte ciphertext and one for 29 bytes, a five-byte body matches nine of the ten weighted observations. This example uses a specified reference table. A release would need to establish how the table was available before submission and how accurately it describes the population. [Public decision adapter](../proof/shared-responder-v2/handoff_profile_policy.rs) · [Ordinary vectors](../proof/shared-responder-v2/handoff_profile_vectors.rs)

The V2 comparison uses a common addressed observation deadline. Both arms request the same one through four bytes at the same socket and with the same negotiated response limit. The real arm returns that prefix from its initial response header. The committed arm either returns its initial prefix linked to the decision or actually returns zero bytes. For a fixed body choice, the observed mismatch mass equals the weight of real prefixes that choice predicts incorrectly, plus the weight of correctly predicted prefixes for which the committed side returned nothing. The two terms are disjoint. This also explains when a public forecast attains its table’s best possible score. [Submission and returned prefixes](../proof/shared-responder-v2/response_header_calibration.rs) · [Exact mismatch accounting](../proof/shared-responder-v2/handoff_profile_outcome.rs)

If the reference scores are calibrated on those real returns and fresh strategy coins are independent of the real outcome conditional on the permitted history, randomizing the choice cannot improve on the best score in the group. A four-byte return distinguishes all unequal ciphertext lengths. Shorter prefixes can agree for many lengths. To apply the result across schedules, the group must contain everything lawfully known at the decision, including prior strategy state. It must retain its correct weight under the policy being evaluated. A later disclosure may enable a different decision if the policy can postpone submission. Quantifying a deployment still requires the probabilities of reaching these deadlines and the observer’s actual stopped marginals. A lower bound on mismatches for a pairing alone gives no lower bound on a distinguishing observer’s advantage. The checker verifies 107 bodies in this comparison, including the 87 in the public header optimizer, and tests the executable choice on 11 cases. [Conditional optimum](../proof/ideal-attestation/header_deadline_mass.rs) · [Verified application comparison](../proof/shared-responder-v2/handoff-calibration-evidence.json)

An offline replay feeds the selector public headers recorded on the original service and checks its decisions on two reserved recordings from the framed service. Giving one vote to each reference chooses an empty body. Giving a vote only to the original model-answer recording chooses a ten-byte body. Both choices are fixed for both sockets before either held-out header is supplied. The first three returned bytes agree in all four comparisons. At the fourth byte, the pooled choice matches only the 26-byte ciphertext and the model-answer choice matches only the 36-byte ciphertext. Thus a positive body size can be chosen from a specific prior public record. The two examples give no coverage estimate for private prompts in a deployment. The recorded chunks are relay transfers. [Development archive replay](../proof/shared-responder-v2/check_archived_handoff_profile.py) · [Decisions and returned prefixes](../proof/shared-responder-v2/archived-handoff-profile.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_handoff_calibration.py > /tmp/handoff-calibration.json
cmp /tmp/handoff-calibration.json proof/shared-responder-v2/handoff-calibration-evidence.json
python3 -B proof/shared-responder-v2/check_archived_handoff_profile.py > /tmp/archived-handoff-profile.json
cmp /tmp/archived-handoff-profile.json proof/shared-responder-v2/archived-handoff-profile.json
```

### Charging a response deadline in the full V2 game

When a request is parked after its handler returns, the checked real and committed round operations take an already selected decision, run the addressed submission and ask for one through four header bytes at that socket. Publication installs that request’s writer at byte zero. A declined, withheld or unsuccessful submission returns zero bytes at this cut. Each operation appends the actual return to the caller’s journal and can poll a different private recipient in the same round. Applying this link requires custody of the journal throughout the run and the decision record created by that execution. [Live round operations](../proof/shared-responder-v2/response_deadline_record.rs) · [Application graph](../proof/shared-responder-v2/response-deadline-evidence.json)

The observer compares two independently stopped journals from the beginning. When their first public difference is an attributable initial header, it counts either a wrong or missing offer, or a matching offer followed by an empty return. It can attribute a decision only if the committed record has the actual prior journal, returned row, socket, requested byte count and negotiated limit. Other public differences, private differences and unequal stopping points keep their own weights. At a deadline chosen from the earlier public observations, the candidate population includes runs whose headers will still agree. Selected runs that supply insufficient evidence stay visible in the coverage total. On every finite weighted population the stopped loss equals the supported prefix misses, plus matching offers with empty returns, plus all earlier, other-current and later first differences. The calculation permits the same source observation to have different committed returns on different trials. [First observable difference](../proof/shared-responder-v2/stopped_response_composition.rs) · [Selection and exact finite counts](../proof/shared-responder-v2/stopped_response_population.rs)

There is a concrete observer for the first response sample after a common history of other events. Its public output carries the socket, requested count and returned bytes. A private delivery carries the completed order’s attempt, context and genuine record. The observer uses the pre-call registration to map that address to the private recipient. When both calls poll the same recipient and return no record, their private observations align automatically. For a delivery, the address and recipient must agree with the registration. If that check fails, an unequal full history stays in the residual cost. The local game step publishes an already completed return once. A release must still establish how its own protected continuation reached that state with the allowed operations and budget. [Concrete observer and registration](../proof/shared-responder-v2/concrete_response_round.rs)

The receiver refinement now derives a delivered record’s registration directly from the order held by its seat before the poll. Submission and writer progress preserve that registration, including when the wire socket differs from the polled socket. At the first response after a common history, the two arms can attach their observations exactly when they selected the same private poll and either the committed poll was silent or the pre-call registrations agree on attempt, context and private home. A delivered record with a different registration stays visible in the full history. The refined replay covers eight affected application crates, the 117-body calibration and the 327-body issued game. It also checks that crediting a delivery to an unrelated registration fails verification. The frequency of these cases in a deployment remains open. Reproduce the refinement from the repository root with `python3 -B proof/shared-responder-v2/check_response_receiver_origin.py` in the qualified Verus environment. [Receiver refinement checker](../proof/shared-responder-v2/check_response_receiver_origin.py) · [Verification record](../proof/shared-responder-v2/response-receiver-origin-evidence.json)

In the full V2 bound an application response can be charged only when the two genuine journal projections match the executed histories through their **first differing full round**. A difference at an earlier handshake or another observable operation still incurs its own cost, even when the eventual headers match. The first-difference categories partition each exterior comparison exactly. A second, more conservative bound substitutes all discrepancies in the attached journals and adds the full-history residual. A trial with a later journal difference and an earlier unexplained full-history difference can contribute to both terms of that upper bound. The proof retains both signed reductions and all four marginal-law equalities. Each direction of the final acceptance bound adds one copy of the capped issued-game term. Quantifying a deployment still requires the actual stopped laws, an implementable simulator, numerical primitive and resource bounds, and evidence connecting those histories to the selected release. Any observable timing or platform event missing from the model needs its own correspondence proof or discrepancy bound. [Full-history accounting](../proof/shared-responder-v2/stopped_response_game.rs) · [Issued-game theorem](../proof/shared-responder-v2/stopped_response_issued.rs) · [Whole-game verification](../proof/shared-responder-v2/stopped-response-game-evidence.json)

For the first response read following a common history of other events, the registered-poll adapter can attach the decision record made by that same committed application call. Consider a disclosed cancellation whose real response publishes, with matching socket, cap, read count and zero-size decision. If the committed response also publishes, the public reads agree. If it returns empty and the receiver registrations permit attachment, the full-game classifier attributes the difference to missing publication after a matching size. Private deliveries keep their own addresses. To apply this result across sampled trials, the release must link each trial's full history to its own call and establish when the worker's disclosure arrived. [Same-call registration and classification](../proof/shared-responder-v2/issued_poll_journal.rs) · [Verification record](../proof/response-token-budget/poll-journal-evidence.json)

For a bounded experiment driven by fair bits, the four trial distributions can be constructed from one weighted initial setup. The setup fixes the environment, host and final test. At each round the sampler can use the random prefix available through that round. Each comparison may pair its application draws differently with the fixed game, provided the pairing preserves their distribution. Both game devices receive the original round inputs. The proof derives the two application distributions and the two fixed-game distributions, then applies the stopped issued-game theorem. Using the result for a release requires showing that the chosen samplers generate the release's executions, including stops, timing and private delivery, and bounding the two exterior discrepancies and the cryptographic term. [Sampled issued-game proof](../proof/shared-responder-v2/issued_trial_sampling.rs) · [Verification record](../proof/shared-responder-v2/issued-trial-sampling-evidence.json)

Six offline executions used the selected Qwen weights and public reference tables chosen before either session began. Both arms used an ordinary Snow transport with the same test packet game. It encrypted a dummy record of the submitted length, while the private application port delivered the selected handler’s genuine result. In every run, the public poll on socket 0 could return independently of the private delivery for the cancelled client on socket 1.

| Preselected stock body size | Real ciphertext length | Committed ciphertext length | Private results delivered (real / committed) |
| --- | --- | --- | --- |
| Five bytes | 31 | 31 | 2 / 2 |
| Ten bytes | 31 | 36 | 2 / 2 |
| No estimate | 31 | No header returned | 2 / 1 |

Even the 36-byte case delivered the genuine five-byte private answer. With one ticket per profile, a public test for the first three zero bytes accepted 3/3 real and 2/3 committed runs. A public test for the complete header encoding 31 accepted 3/3 and 1/3, an acceptance-rate gap of two thirds on these six controlled runs. Each writer used the actual returned ciphertext, and each receipt digested that socket’s ciphertext. [Local execution and tests](../proof/shared-responder-v2/profiled_sessions.rs.in) · [Test record](../proof/shared-responder-v2/profiled-response-sessions.json)

A separate finite-law theorem asks what a simulator can reproduce when two genuine response lengths give different public header prefixes. The same environment chooses an addressed header sample in advance, privately selects one of two alternatives with a fair bit, and tests whether the observed bytes match that choice. A missing or incomplete sample fails the test. If both live alternatives give a strategy the same complete permitted view and coins through that deadline, it can match at most one of the two prefixes. Let `f` be the verified real acceptance floor and `e` the fraction of ideal fork weight for which the required correspondence is unproved. The real acceptance probability minus the ideal probability is at least `f − (1 + e)/2`. This uses separate actual marginals and includes stopped runs. Applying the result to a release requires the same admissible environment, the real floor and coverage of all allowed disclosures, including timing. Estimating these terms requires both a real publication rate and evidence that covers each permitted strategy through the deadline, including strategies that postpone submission. In the local two-socket run, the request ciphertexts were equally long but the cancellation poll differed. Those runs therefore cannot establish the same permitted history for the two private choices. [Finite-law theorem](../proof/response-header-choice/choice.rs) · [Qualification record](../proof/response-header-choice/evidence.json)

For a successful initial response-header read, the proof now gives the exact common prefix for any two allowed body lengths. The first two bytes always agree. The third agrees when both ciphertext lengths fall in the same 256-byte interval. All four agree only for equal lengths. The ciphertext length is the body length plus 26, so bodies of 229 and 230 bytes already differ at the third byte. If the policy knows a body interval before submission, choosing its lower endpoint matches every possible body through the endpoints’ common prefix. Applying this guarantee requires both addressed writes to reach that read and the true body to lie in the interval. For the observation that records this addressed read or its absence, any test’s acceptance is exactly its score on the common prefix weighted by the probability of delivery, plus its score on absence weighted by the probability of absence. In the local replay above, ciphertext lengths 31 and 36 agree through byte three. The missing delivery accounts for the entire three-byte difference. At byte four, the wrong length accounts for one more failed test. A release still needs its own delivery probabilities and evidence for observations outside this projection and subsequent actions. [Exact prefix and interval proofs](../proof/response-header-choice/choice.rs) · [Qualification and negative controls](../proof/response-header-choice/evidence.json)

The registered-response proof applies the header test at a round selected in advance. On source publication it takes the response body from the handler record on that socket and reads the header from the returned public event. On committed publication it uses the chosen length after clipping to the negotiated cap. A private reply to another client in the same round has no effect on the header test. The resulting probability bound uses each execution’s own weighted histories. Applying it to a deployment still requires a mapping from each observed socket to its connection, the two actual history distributions and evidence of what reached the strategy before submission. [Registered response proof](../proof/response-header-choice/registered.rs) · [Joint verification](../proof/response-header-choice/registered-evidence.json)

A bound is available before submission for the selected tokenizer. Charge one byte for each ASCII input octet and three for every other octet in a vocabulary entry. The verified checker executed the production lookup for all 151,669 entries. Each costs at most 144. The decoder proof carries a three-byte reserve for unfinished UTF-8 across tokens, including final replacement. For an authenticated request with token ceiling `U`, the selected handler's response body is therefore at most `144 × U` bytes. Rejection and cancellation give an empty body. The stock profile enforces a ceiling of 256, giving an upper bound of 36,864 body bytes. This is a bound on all successful decodes, including outputs that cross token boundaries. [Tokenizer proof and executable table check](../proof/response-token-budget/budget.rs) · [Selected handler and writer](../proof/response-token-budget/application.rs)

If the environment fixes a one-token ceiling in advance, every published response has ciphertext length between 26 and 170. The first three header bytes on that socket are consequently `00 00 00`. An executable comparison policy can choose a zero-byte body before submission using only the nominated socket. The real and committed calls each return those three bytes on publication and an empty vector otherwise. The proof retains the independently addressed private poll in each journal. It still needs the delivery probabilities to compare the stopped public observations and more information to match byte four. The CLI ordinarily encodes the actual token count inside the private request. Applying the narrower ceiling requires the same prior restriction in the two experiments and correspondence to the CLI submission on that connection. [CLI input](../proof/response-token-budget/client.rs) · [Executable rounds](../proof/response-token-budget/policy.rs) · [Verification record](../proof/response-token-budget/evidence.json)

A local replay ran the one-token policies through the selected Qwen worker and Snow transport on two sockets. With a zero-byte choice, the published real and committed plaintext operands had lengths 15 and 10. Their headers encoded 31 and 26, and both private ports delivered the genuine result. When the local adapter withheld the designated response, both reads returned zero bytes while a poll on the other socket delivered its completed record. In a third schedule the policy words were fixed at 5 and 0 before the applications opened their sockets. The selected real and committed calls both returned the four bytes encoding 31. The complete encrypted frames, receipts and private records matched on both sockets under the fixture's deterministic handshakes. Across the schedules, twelve disabled submissions made zero game calls. [Local application replay](../proof/response-token-budget/local.py) · [Recorded observations](../proof/response-token-budget/local-evidence.json)

For larger ceilings the same policy can make a three-byte prediction from public inputs. Let `M` be the smaller of the negotiated response cap and `144 × U`. The eligible body interval has `1 + floor((M + 26) / 256)` distinct three-byte headers, at most 145 for the stock profile. The policy has one permitted representative for each header and submits its chosen representative on the nominated socket before sampling the response. For each fixed true body in the interval, exactly one choice matches its three-byte header. A uniform choice independent of that body therefore matches with probability one divided by the number of choices, before accounting for publication or other observations. Counting representatives supplies no independence assumption and no delivery rate. [Representative construction and count](../proof/response-token-budget/buckets.rs) · [Addressed source and committed calls](../proof/response-token-budget/policy.rs)

For the **full four-byte header** in a one-token run, the policy can compute a smaller set of possibilities before processing any private input. Running the selected decoder over every public vocabulary ID, including final UTF-8 repair, gives 93 distinct body lengths including zero. The largest is 128. The proof covers successful decodes at every output capacity, an empty generation, and the empty record on failure or cancellation. It connects the genuine result already held on an authenticated seat to one unique eligible length at or below the response cap. Some vocabulary IDs may never be selected by the model in a particular workload. [Public length set](../proof/response-token-budget/singleton.rs) · [Parked record and full frame](../proof/response-token-budget/full_record.rs)

The executable policy reduces one 16-bit word modulo the number of eligible lengths and submits the corresponding length on the nominated socket. With all 93 lengths eligible, the first 64 choices have 705 words each and the other 29 have 704. For a fixed parked result, these are exact counts of words that submit its correct full header. Interpreting them as probabilities requires a uniform word independent of that result. The source call proves that any published four-byte response describes the same record held before the choice. Either call can still be withheld. In the fixed-bit packet comparison, when both seal operations have their required origins and use the same directional key, a matching size gives equal complete frames and equal receipt digests. Deployment must establish those seal premises, delivery behavior and the other allowed observations. [Word counts](../proof/response-token-budget/coins.rs) · [Checked calls and seal conditions](../proof/response-token-budget/full_record.rs) · [Decoder and protocol evidence](../proof/response-token-budget/evidence.json)

The same four-byte test can be run separately on each application's returned bytes. Choose a socket and expected body length before the two runs. The real test accepts exactly when that socket publishes a held result with that length. The committed test under the modulo policy can accept only on a word selecting the nominated length, even if the scheduler sees the word and makes a different publication decision for every word. With all 93 lengths eligible and uniform words, its acceptance probability is therefore at most 705/65,536 (about 1.08%). If the same test accepts with probability `f` in the real population, the real acceptance probability exceeds the committed one by at least `f − 705/65,536`. This bound concerns the specific modulo policy and a fixed test. Other policies can exploit lawful information available before submission. In the local Qwen replay the test expected five bytes. It accepted only the real return in the 31/26 case, rejected both withheld returns, and accepted both returns in the 31/31 case. The release value of `f` remains open. [Executable test and ideal acceptance bound](../proof/response-token-budget/header_test.rs)

The request-origin proof starts with a genuine addressed CLI read and send. Only a fresh ready read followed by publication creates its witness. The witness records the socket, private recipient, authenticated endpoint, read ordinal and request body. The same call appends the logical request and the corresponding raw initiator-send row. Stopped and oversized reads are refused. Repeating an already-completed prompt can submit an earlier ready body without creating a new witness. [Private read and submission](../proof/response-token-budget/submission.rs) · [Retained request](../proof/response-token-budget/retained_request.rs)

The witness survives any sequence of the checked socket input, dispatch, write-progress and write-return operations, including partial transfers, refusals and traffic addressed to another client. A private admission can install a grant, and an independently addressed private poll can advance its own history. Both preserve the original request and recipient. When the selected producer is ready on the nominated socket, its actual four-byte header sample uses that request's endpoint, request bytes and publication record. A publication describes a genuine response bounded by 144 bytes per allowed token, with the smaller public length set for a one-token ceiling. If the producer is not ready, the application and journal stay unchanged. If the submission is withheld, the header read returns empty. This establishes request identity along the covered operations. A release still needs evidence of which operations its scheduler permits and the probability of reaching and returning these observations. [Transport contracts](../proof/response-token-budget/continuity.py) · [Combined qualification](../proof/response-token-budget/retained-evidence.json)

The private delivery proof follows the same read through selected-model preparation and the actual response submission. Submitting a prepared response preserves the original read, request ciphertext and request log entry. Further socket I/O can then run under the same witness. An early private poll or a poll on another seat leaves the original request live. The addressed poll completes exactly when its receipt writer has finished. It then appends the genuine produced record to the original recipient, ends that seat, and identifies the flushed receipt as the framed digest of the response ciphertext. This covers successful delivery and every returned poll in this path. The probability that the scheduler permits completion is a separate obligation. [Private receipt and delivery](../proof/response-token-budget/private_receipt.rs)

A separate local run exercised the full deferred source path with the selected Qwen handler. Before authentication, the addressed socket waited and made zero input reads. After authentication, the one-token reader consumed the scripted input `hello` and EOF. The source parsed and published the request once, and the authenticated response contained `Hello`. The real header sampler returned `00 00 00 1f`, the five-byte test accepted, the service validated the receipt, and the addressed private completion succeeded exactly once after the receipt flush. The run used the development issuer and controlled Snow transport. [Deferred CLI and Qwen replay](../proof/response-token-budget/deferred_local.py) · [Run record](../proof/response-token-budget/deferred_local-evidence.json)

For repeated response rounds, a public policy can install a table of eligible body-length ranks before any private input. Duplicate entries give lengths different weights. For a table with `m` entries, a rank that appears `a` times has exactly `floor(65,536/m) × a` words plus its occurrences in the first `65,536 mod m` entries. The committed call records the chosen length on the nominated socket, the returned bytes, and any separately addressed private delivery. [Weighted policy](../proof/response-token-budget/weighted.rs) · [Returned observations](../proof/response-token-budget/round_law.rs)

The adaptive proof holds a separate session and journal in each arm. Each conditional ticket records the actual successor state as well as its returned observation. At a common history the comparison pairs as many identical joint returns as the two next-return histograms permit. The public header, sampled socket, private poll, recipient and delivered record all participate in the comparison. After a match the two runs continue from their own successor states. The first difference or unresolved invocation costs the remaining ticket weight once. A completed read of zero bytes retains its own row. The resulting bound applies to every stopping rule and Boolean test on this history, with each arm's votes counted on its own fresh finite tapes. The pairing uses both distributions only in the proof. It requires complete conditional ticket counts for the chosen application workload and schedule. [Genuine application tickets](../proof/response-token-budget/response_law.rs) · [Separate tape counts](../proof/response-token-budget/tape_law.rs) · [Verification record](../proof/response-token-budget/adaptive-evidence.json)

A public histogram can be compiled into that policy. Supply one nonnegative count for each eligible rank and a positive total `M`. At cumulative count `C`, the compiler ends the rank's block at `floor(65,536 × C / M)`. Every 16-bit word selects one slot. For a test accepting `k` of the `N` eligible ranks, the difference between its probability under an independent uniform word and its probability under the reference histogram is at most `min(k, N − k) / 65,536`. With 93 ranks, every such test has error at most 46/65,536, about 0.071 percentage points. The reference implementation installs 65,536 rank entries once. Applying this bound requires an authorized reference histogram and a uniform word at the decision under study. Conditioning on a later publication, or on a socket selected using that same word, requires its own joint law. [Histogram compiler and event bound](../proof/response-token-budget/calibrated.rs)

For one four-byte read on a socket and cap fixed in advance, each arm can return the header or empty bytes. Every Boolean test of those returned bytes has probability difference at most the rank rounding error plus the larger of the two nonpublication probabilities. The source population must count every parked result of each rank, including those subsequently withheld. The comparison population must give each sizing word equal weight. Publication may depend on the word. Neither the archive nor the compiler supplies the deployment's conditional populations. [Returned header bound](../proof/response-token-budget/returned_calibration.rs)

A fallback that has no reference histogram can give each eligible one-token length one table slot. For a fixed socket, cap and four-byte read, suppose the comparison word is uniform before publication. Let `N` be the number of eligible lengths. For any source distribution on those lengths, a test of the returned header or empty bytes has acceptance gap at most `1 − floor(65,536/N)/65,536` plus the larger of the two nonpublication rates, capped at one. Both populations count withheld calls. With 93 lengths and complete publication in both arms, the guarantee is only 98.93 percentage points. This bound quantifies what the fixed table guarantees across workloads. An actual deployment gap still depends on its execution laws. [Uniform table](../proof/response-token-budget/uniform_policy.rs) · [Returned-header bound](../proof/response-token-budget/universal_header.rs)

At the stock 256-token ceiling, the simulator can also make a decision without knowing the request’s private token limit. For a public ceiling `U` and negotiated cap, it selects a body length by reducing one 16-bit word modulo `1 + min(cap, 144 × U)`. An actual source call retains the parked length even when publication fails. Its comparison call retains the selected word and the decision record that produced its returned bytes. A smaller ceiling requires evidence that the request falls within it. [All-ceiling decision and returned prefixes](../proof/response-token-budget/interval_policy.rs)

For any preselected one- or two-byte read at the stock cap, every published response has the same prefix. A Boolean test’s acceptance gap is exactly the difference in publication probabilities if it distinguishes that prefix from empty, and zero otherwise. For three or four bytes the proof counts the words matching each parked source length, averages those counts over the full source population and accounts for the larger arm-specific nonpublication rate. At the widest stock interval there are 36,865 possible lengths. The last three-byte prefix has only 27 matching words out of 65,536. A specific four-byte header has one or two. These counts explain why the full-header guarantee can be weak even with complete publication. Private deliveries and later calls retain separate proof obligations. [Returned-prefix theorem](../proof/response-token-budget/interval_event.rs)

For a direct four-byte read on socket zero, consider the public header `00 00 00 20` from a six-byte response body. With the stock ceiling of 256 tokens and the 61,440-byte cap, only words 6 and 36,871 select that body length. The accepted count over one population of 65,536 fair words is precisely the number of those two calls that publish. Either or both may fail. If the source returns this header with probability `p` across its own population of addressed calls, the signed source-minus-comparison gap on this test is at least `p − 2/65,536`. The denominator includes withheld calls. A source that always returns this header in the stipulated population therefore yields a gap of at least 99.9969 percentage points for this particular policy. In the one-round game, the observer can also stop or select another operation. For a comparison world whose addressed returns follow the issued stock decision, the same two-word upper bound applies over every positive-weight setup. A source transition table supplies a lower bound on `p` through its certified accepts. Estimating deployment rates requires evidence about the actual setup and returns. [Original one-round game and source bound](../proof/response-token-budget/sampled_stock.rs) · [Exact returned counts](../proof/response-token-budget/stock_header.rs)

A second test accepts any four-byte header announcing 26 through 314 ciphertext bytes. The source driver starts with a new session and a two-token CLI prompt. It relays the challenge, offer and both handshake flights, submits the private prompt, forwards the actual request writer’s bytes and asks the service on that context to process them. At the negotiated 61,440-byte response cap, it invokes the selected producer and requests four public bytes on socket zero. Every accepted header comes from that invocation’s raw responder reply. The callable test reads the returned public bytes. It rejects an early stop, an empty read or a missing publication. [Fresh connection and request grant](../proof/response-token-budget/fresh_request.rs) · [Selected producer](../proof/response-token-budget/retained_publication.rs) · [Public test from startup](../proof/response-token-budget/fresh_publication.rs)

An offline Qwen/Snow replay ran that driver three times from a new session. A successful handshake and publication returned `00 00 00 20`; the client verified the receipt and completed private delivery once. With the same prompt and a silent responder, the producer still computed `Hello!`, but the header read was empty and the client received no private answer. Rejecting authentication stopped the third run before the first prompt read or worker poll. Only the first run passed the public test. [Fresh-session fixture](../proof/response-token-budget/fresh_local.rs.in) · [Run record](../proof/response-token-budget/fresh_local-evidence.json)

In the fair-word comparison, the terminal read is designated in advance. Earlier choices can depend on their histories, and an earlier stop earns zero. At most 578 of 65,536 fresh words can select one of the 289 eligible lengths. This bounds the unconditional acceptance probability of a faithful stock comparison by 0.882%. If the source accepts with probability `p` under the same test, its signed acceptance gap is at least `p − 578/65,536`. Applying that inequality to a release requires the distribution of the complete source runs, including failures, and correspondence between the comparison's scheduled observations and the experiment. [Terminal test and finite-game bound](../proof/response-token-budget/stock_range.rs)

For a specified finite source population, the batch runner executes the fresh driver on each supplied input and retains its original setup and weight. An unavailable input contributes its full weight and zero accepts. For the returned runs, the score on public bytes agrees with the originating raw responder publication. If total weight is W > 0 and F is the sum of the disjoint failure weights, source acceptance is exactly (W − F)/W. A faithful stock comparison on its own preparation outcomes accepts with probability at most 578/65,536. Its signed gap from the source is therefore at least 1 − F/W − 578/65,536, measured as source acceptance minus comparison acceptance. Applying this result requires weights for the release’s complete experiment, including unavailable runs, and a correspondence for the preparation and terminal observations in each arm. [Executable batch](../proof/response-token-budget/fresh_batch.rs) · [Failure weights and comparison theorem](../proof/response-token-budget/fresh_mass.rs)

A separate verification follows a successful first grant through server dispatch, request relay and the batch runner. A response attempt requires a prior grant. The seat receiving its first grant therefore has a response due. For this driver, the batch categories for a missing endpoint, an issued call without its returned record, and a first response already attempted are unreachable when the driver returns. Startup and grant failures, cap mismatch, an unavailable input and a responder that withholds its reply can still contribute failure weight. The invariant and driver use the same rebuilt application imports. [Qualification and mutation controls](../proof/response-token-budget/grant_ready.py) · [Verification record](../proof/response-token-budget/grant-ready-evidence.json)

The transport helper takes an addressed responder submission and a live session pair. Under the model’s primitive laws, it sends and opens the request and response on that pair, and the raw reply carries the ciphertext of the supplied response with its sixteen-byte tag. The application proof still needs to establish that the deployed grant selects that provider and session on the actual raw-port call. [Paired transport exchange](../proof/response-token-budget/source_cipher.rs)

The fresh driver can select a raw provider that owns both ends of a Noise pair. On a returned issued step, the driver locates the original request and its immediately following silent receive grant by their positions in the application log. The pair's transcript matches the first flight and completed second flight recorded for that order. If the dispatcher makes the next raw call, the provider sends the selected producer's exact response on that pair and the public read returns its header. If the dispatcher makes no call, the test rejects. This specialization links the provider to the enrolled software session. Showing that the scheduler always forwards an eligible first send and that measured setup binds the enrolled keys to the authorized offer are additional obligations. [Application and provider](../proof/response-token-budget/provider_publication.rs) · [Qualification](../proof/response-token-budget/provider-driver-evidence.json)

The guarded provider checks the key and binding in the issued offer before returning it. If the selected order reaches approval, its approved key and binding match the enrolled session under the common digest premise. The guard was checked against changes that accept an unrelated key or binding. [Approval theorem](../proof/response-token-budget/approved_provider.rs) · [Verification record](../proof/response-token-budget/approved-provider-evidence.json)

A separate source proof follows one successful handshake from the service's original offer through the client's approval. The same service state that encodes the offer consumes the client's first flight, and that same approved client consumes the returned second flight. Given agreement of the two digest implementations and the Noise Diffie–Hellman law, each endpoint's send key equals the other endpoint's receive key. At counter zero the corresponding sealed record opens under the primitive authenticated-encryption inversion law. The theorem also identifies the issued evidence and the approved deployment and limits. An incremental interface retains the service while the offer is on the wire. Given the client's matching pending handshake, it moves those exact endpoint channels into the existing packet sender and receiver at their initial counters. A local Snow replay tested offer rejection and acceptance with a fixture verifier, then exchanged request and response bytes on channels from a single retained issuer. A separate scheduler transition consumes the approved initiator once and checks its first flight against the addressed game reply. The joined driver completes the scheduler's first flight with the original issuer, retains both resulting channel states, and ties their two sends and two opens to four addressed raw operations and the resulting receipt. Its transport entry accepts both records as arguments. The inference entry instead validates the decrypted request, checks the policy-approved model digest, runs the selected Qwen producer with the negotiated limits, and ties that invocation’s gated response to the delivered record and receipt. [Selected handler and controls](../proof/armed-scheduler-flight/handler-evidence.json) · [Joined driver and controls](../proof/armed-scheduler-flight/join-evidence.json) [Exchange](../proof/approved-issuer-transport/exchange.rs) · [Verification record](../proof/approved-issuer-transport/evidence.json) · [Local run](../proof/approved-issuer-transport/local-evidence.json) · [Scheduler first flight](../proof/armed-scheduler-flight/evidence.json)

On a successful approved source handshake the client can send any body within its negotiated limit to the original issuer. With a ready handler and the specified Noise primitive laws, the service invokes that handler exactly once on the client's bytes. The client authenticates the response and returns the status and body selected from that same invocation. The proof includes cancellation, rejection, internal failure and an oversized handler result. Eight local Snow sessions exercised these paths and the 61,440-byte limit using a fixture offer verifier. The theorem ends at the client’s authenticated result, before the receipt and the scheduled private delivery. [Source proof](../proof/approved-issuer-delivery/application.rs.in) · [Verification and controls](../proof/approved-issuer-delivery/evidence.json) · [Native runs](../proof/approved-issuer-delivery/local-evidence.json)

In an offline replay the selected provider handled the handshake and data operations. Only setup and offer issuance used the fixture adapter. The client received the 32-byte ciphertext for the two-token prompt, and a separately initialized transport reproduced it and opened the six-byte answer. The service accepted the receipt and private completion occurred once. This run used deterministic coins and a fixture offer verifier. [Native replay](../proof/response-token-budget/selected_provider_local-evidence.json)

For the selected fresh driver, an eligible first receive grant reaches one addressed responder send for the parked response. The selected provider seals those bytes and returns the header used by the public test. Its acceptance therefore reduces to reaching the retained request, selecting the required response cap of 61,440, and obtaining the grant. Determining the probabilities of those events still requires the workload law. [Scheduler qualification](../proof/response-token-budget/scheduled-grant-evidence.json) · [Driver qualification](../proof/response-token-budget/scheduled-driver-evidence.json)

A separate workload assigns one of four setups to each possible two-bit input. The enabled setup published a header. The silent responder, rejected offer and unavailable input each scored zero. Enumerating every setup gives exactly 25% source acceptance for this workload. If the stock comparison uses the specified gate that reaches the read only in the enabled and silent setups, and its returns follow the stock rule, the signed probability gap is at least 64,380/262,144, approximately 24.56 percentage points. This measures how often one public test distinguishes the two executions. Converting response lengths into information about private answers would require a separate model of those answers. [Workload and comparison bound](../proof/response-token-budget/four_setup_law.rs) · [All four outcomes](../proof/response-token-budget/four_setup_local-evidence.json)

The revised ARM64 client ran under emulation against a local x86 Nitro development enclave. With the prompt `hello` and token limit two, the client returned `Hello!`. The observed response header announced 32 ciphertext bytes, and the receipt matched their SHA-256 digest. The independent offline replay checked the recorded frames and offer. This supplies one successful execution of the tested workload. [Hardware run and replay](../proof/v2-arm64/README.md) · [Recorded artifact identities and results](../proof/v2-arm64/two-token-session.json)

A subsequent development campaign fixed its three launch slots, public test and no-retry rule before collecting data. All three fresh enclaves produced the same four-byte header and each client verified a matching receipt. All three scheduled starts counted. If the stock comparison has conditional probability at most 578/65,536 of passing each next slot given earlier outcomes, its probability of three credits is at most (578/65,536)³, approximately 0.0000686%. The three observed source outcomes describe this development campaign. Applying the count to the release requires correspondence for the release workload, observations and failures. [Prospective rule](../proof/v2-arm64/two-token-campaign.md) · [Offline replay of all slots](../proof/v2-arm64/two-token-campaign-evidence.json)

Four local Qwen/Snow sessions started independently with the same two-seat fixture. Each made one direct four-byte read on socket zero. The source returned `00 00 00 20`. The comparison returned the same bytes at words 6 and 36,871, and `00 00 00 1f` at word 5. All four published, verified the receipt and delivered the six-byte private body. The inputs were selected to check the counting result. [Direct-read fixture](../proof/response-token-budget/interval_local.rs.in) · [Native run record](../proof/response-token-budget/interval_local-evidence.json)

On the ideal fair-bit tape, for every fixed prior bit prefix each sizing word has exactly one sixteen-bit extension. Summing any nonnegative score on those words, including a test that accepts an empty return, gives its exact unnormalized vote count. The bounded cursor passes the next sixteen bits to the addressed submission. Two successive calls that obtain a full word use adjacent blocks, including when publication is withheld. With fewer than sixteen bits left, the adapter leaves the application, response journal and cursor at the pending cut. The full-game connection also needs the operational meaning of each selected ticket. [Fair word law](../proof/response-token-budget/fair_word.rs) · [Cursor continuity](../proof/response-token-budget/fair_cursor.rs) · [Verification record](../proof/response-token-budget/fair-word-evidence.json)

The original trial sampler can draw a response ticket number from each newly available sixteen-bit block. For any finite depth, decoding these blocks preserves the exact vote count for every Boolean test on word tapes. In the sampled trial the initial state, environment, host and terminal test come from the selected setup. For a weighted setup law, the mass of accepting trials is the sum of the conditional word-tape vote counts multiplied by their original setup weights. This supplies the fair draws for a response kernel with 65,536 tickets at each reached call. To apply the bound to a full application experiment, those tickets must describe the actual returns, successor states and stops of that experiment. [Stopped response tests on bits](../proof/response-token-budget/fair_horizon.rs) · [Original trial sampler and setup weights](../proof/response-token-budget/game_word_trial.rs)

For the stock response operation, an executable driver holds one fixed policy and the history of its earlier addressed reads. Before each invocation the policy selects a socket, publication flag and read width, or stops. Each arm updates its history with the bytes that its own call actually returned. The independently selected private poll goes to the application and its result goes to the environment. On the comparison arm, stopping consumes no sizing bits. A selected call with a short tape preserves the driver's history and the application's state. A reached action with enough bits still requires a pending request on the selected stock-cap socket. [Public selection and application calls](../proof/response-token-budget/public_sizing_driver.rs)

The response dispatcher also accepts the current public signal from an environment command in the joint game. The host receives the signal and its prior public history. The environment's local command carries the private poll address. A completed response appends the signal and addressed public read to the host history and preserves the private delivery for the environment. If the host chooses another operation, the dispatcher hands that action and its command back to the enclosing application. The enclosing scheduler must execute the action and account for its observations before resuming. This response-only adapter ends at that handoff. The mixed dispatcher below covers subsequent response and receipt transfers. [Environment command and host dispatch](../proof/response-token-budget/signaled_sizing.rs)

In a second local replay, two independently enrolled seats in each arm used the verified host with an ordinary test environment. The environment issued signal `00 01 02`, then used the first returned prefix to issue `01 01 04`. It polled recipients one and zero before either receipt was ready. Both polls returned empty. The next signal, `ee`, passed back to the enclosing test driver, which finished both frames, checked both receipts in each arm and delivered each pending private record once. [Signaled replay](../proof/response-token-budget/signaled_local.rs.in) · [Native evidence](../proof/response-token-budget/interval_local-evidence.json)

One mixed dispatcher now executes response submissions, response or receipt byte transfers, and acknowledgments on their addressed sockets. The host sees the previous public signals and returns. The game round also retains the private record from that invocation’s poll, at its registered attempt and context. A wire action can therefore deliver a record on another socket. On a completed operation the wrapper records the full application state and journal on entry and return, together with the selected action, command and coin. On the source side this state includes the deadlines. On the comparison side it includes the bounded sizing cursor. [Mixed dispatcher and transition records](../proof/response-token-budget/mixed_sizing.rs)

In a local Qwen/Snow run, the same frame reader in each arm requested the body length advertised by two successive public header fragments. It requested 32 bytes in the real arm and 31 in the comparison arm. Each arm recorded twelve consecutive mixed operations. These included all 36 bytes of socket one’s receipt. A poll during socket zero’s response acknowledgment delivered socket one’s private record exactly once. Both arms used the same registered socket mapping and completed their receipt checks. The initial preparation of socket one’s receipt and the checks after the environment stopped lie outside those twelve rows. [Verified frame reader](../proof/response-token-budget/mixed_frame_host.rs) · [Replay](../proof/response-token-budget/mixed_local.rs.in) · [Evidence](../proof/response-token-budget/interval_local-evidence.json)

A fixed table can register those transitions. Its lookup key consists of the prior application state, local command, host action and coin. A second registration with the same key must agree on the successor, public return and complete private reply sequence. The chronological checker also requires the environment to have issued the recorded command and signal, and the host to have selected the action from its public history. After the last recorded call the game continues from its recorded successor on the unused tape. A stopped test has an exact vote when the tape ends or the original environment stops at that history. [Transition consistency and continuation](../proof/response-token-budget/recorded_world.rs)

The sampled game and the application use separate Rust definitions for their private replies. The conversion preserves reply kind, address, payload and ordering. For any finite trial population and a world agreeing with the fixed table, the mass of certified accepting trials is a lower bound on acceptance. Adding the entire weight of unresolved trials gives an upper bound. This counts incomplete and conflicting evidence conservatively. The source interprets an in-range sampler index as its 16-bit word. The comparison transitions have a unit coin because their state already holds the bounded bit tape. [Recorded trials in the original game](../proof/response-token-budget/recorded_trial.rs)

The comparison can initialize a private sizing tape by drawing fair bits independently at each weighted setup. The observer receives the original setup, and the cursor starts at offset zero. For a horizon of `d` rounds, preloading `16d` bits gives exactly the same accepting mass as drawing sixteen fair bits per round and supplying a word only on a submission. This holds for every full-history test when both presentations use the same transition function on the session, journal, command, selected action and optional word. The environment may stop based on private deliveries, and the host may select its next action from its public history. The equality concerns two ways of supplying coins to the comparison arm. [Initialized trial population](../proof/response-token-budget/preloaded_trial.rs) · [Equality in the original game](../proof/response-token-budget/stored_game.rs)

Each completed call supplies two records of the same execution. One retains the initial and final tape position. The other retains the session, journal and optional word supplied to the application. The proof builds both transition tables from those records and rejects conflicting entries, including distinct tapes that produce the same key after projection but different results. The observer’s own command and host action determine which entry to look up next. A wire operation uses the same entry for every unused word. Reaching the round limit or a genuine environment stop determines the vote. A missing entry leaves the trial unresolved. For a fixed continuation on unrecorded calls, the certified accepting weight bounds online acceptance from below. Adding all unresolved weight bounds it from above. Applying that interval to a deployed system requires its reached transitions to agree with the modeled world. [Returned record](../proof/response-token-budget/issued_bank.rs) · [Paired table construction](../proof/response-token-budget/cursor_bank.rs) · [Lookup and unresolved weight](../proof/response-token-budget/online_lookup.rs) · [Transfer of certified votes](../proof/response-token-budget/bank_game.rs)

Both arms now have an automatic lookup for the same observer on a common weighted setup. Each arm follows its own execution. The original source lookup keeps the word supplied to the recorded call, including wire operations. Let each arm’s lower count be the weight of certified accepts and its upper count be that weight plus unresolved trials. The signed source-minus-comparison difference lies between the source lower count minus the comparison upper count and the source upper count minus the comparison lower count. Dividing by their common positive mass gives an interval for the probability difference. Disjoint intervals certify a positive absolute gap. When both arms have complete coverage the interval gives the exact difference. These bounds apply to operational worlds that agree with their registered transitions. [Source lookup](../proof/response-token-budget/source_lookup.rs) · [Two-arm acceptance interval](../proof/response-token-budget/two_arm_interval.rs)

The source dispatcher also has an entry point that takes no sizing word. An enabled submission passes the selected socket and its parked response to the service. The compatibility entry point attaches its supplied word after the call, preserving the successor, public return and addressed private replies. The source table can erase this label and reject entries with the same state, command and action but different results. When a fixed source transition function represents these calls, a certified vote covers every artificial word at the same setup. Private draws and failures that affect the result still need a place in the operational state or setup law. Timing and computational cost require separate measurements and bounds. [Source dispatcher](../proof/response-token-budget/mixed_sizing.rs) · [Consistent word-free records](../proof/response-token-budget/unit_source.rs) · [Setup weights](../proof/response-token-budget/unit_population.rs)

Three independently initialized local Qwen/Snow sessions compared the source entry point without a sizing word against the compatibility entry point at words 0 and 65,535. All three returned the header `00 00 00 20` on socket zero, agreed on nine public returns, verified the receipt at context one and delivered the same six-byte private body once. In a separate parked session, disabling submission produced zero raw responder calls. Enabling submission with a silent responder produced one raw call with the parked operand. Both returned empty headers and delivered no private record. [Native fixture](../proof/response-token-budget/interval_local.rs.in) · [Run record](../proof/response-token-budget/interval_local-evidence.json)

For a four-byte source read, the proof checks the raw responder exchange at the offset where this invocation began. An appended entry must carry the expected responder address and the actual parked operand. Publication requires a response with sequence number zero, a ciphertext sixteen bytes longer than that operand, and a frame whose length and payload match the ciphertext. The public read returns the frame’s first four bytes. A call that appends no entry, an issued call receiving no reply, and an incompatible reply all earn zero credit for the header announcing 32 ciphertext bytes. In the one-round test, each setup can earn credit once from a matching registered record. If the fixed source agrees with each registered transition for every sizing word and the credited setups have weight `B` out of total positive weight `W`, the signed source-minus-comparison gap is at least `B/W − 2/65,536` for a faithful stock comparison. Establishing which setup weights describe a release remains open. [Raw reply and issued read](../proof/response-token-budget/source_publication.rs) · [Setup-weighted raw evidence](../proof/response-token-budget/raw_setup.rs)

With a smaller reservoir, the finite-word proof tracks exhaustion at the submission where the next word is unavailable. After putting the two counts on a common denominator, the difference from the unlimited sampler’s acceptance probability is at most the probability of exhaustion within that horizon. Intervening wire operations consume no words. The executable wrappers select the command and host action first and share one application call that receives only the selected block. Their recorded rows retain the command, selected action, public return, addressed private replies and successor session and journal. Applying the equality to a deployment still requires evidence for its entropy and failure law and a transition function that agrees with its reached calls. [Finite cursor and stopping reasons](../proof/response-token-budget/compact_cursor.rs) · [Original game transitions](../proof/response-token-budget/compact_game.rs) · [Executable comparison](../proof/response-token-budget/lazy_sizing.rs)

Two independently enrolled local comparison sessions exercised the two storage methods with the same scripted choices. All thirteen command and return rows matched, including their addressed private deliveries. The disabled submission requested word 7 and the enabled submission requested word 5. Wire operations and the separate stop ignored a distinct test word. With three bits left in the bounded tape, the final submission reported exhaustion in both sessions. Both sessions checked their complete frames and receipts. These are functional observations for the scripted choices. [Local replay](../proof/response-token-budget/storage_local.rs.in) · [Execution record](../proof/response-token-budget/interval_local-evidence.json)

For a finite sequence of addressed response calls, each arm can run on its own tape and stop on its own history. At any still-matched history, pair returned byte strings of equal value, then count how many of those pairs differ in read address, read width, poll address, recipient or delivered private record. Subtracting that residual count gives the number of fully matched response rows. Only those pairs continue, each from its actual successor state. An unresolved call, a completed call with no read and an addressed read returning zero bytes have separate representations. These fully matched rows supply the per-call counts in the finite-horizon bound below. For a fixed published prefix versus an empty return, the byte-pairing loss is exactly the absolute difference between the two publication counts when those are the only possible outcomes. The private residual must come from the same pairs. [Joint response rows across calls](../proof/response-token-budget/prefix_horizon.rs)

For the original game’s two full-history tests, the response-row bound contributes one term. Each arm contributes its own additional mass for tapes where the full test and its response-only projection give different votes. The theorem sums these three terms at each positive-weight setup and then uses the original setup weights. Both trial laws have total weight equal to the setup weight times `65536^d` at depth `d`. A test that stops between response rows needs its discrepancy counted on that arm. Applying the formula to a release requires evidence for those two exterior masses as well as the conditional response populations. [Setup-weighted full trial comparison](../proof/response-token-budget/whole_trial.rs)

In the local Qwen/Snow replay, the first request allowed two generated tokens and the sizing rule used the stock ceiling of 256. Both arms returned `00 00` on socket zero and found no private record ready on socket one. The accepted receipt made the first private answer eligible for delivery. The returned prefix selected a four-byte read on socket one. In each arm this second call returned `00 00 00 1a` and delivered the genuine six-byte answer to recipient zero. Both arms subsequently completed the cancelled request for recipient one exactly once. The frame reader took each body length from the completed public header and requested the body in chunks of up to eight bytes. In the recorded response-transfer sequence on socket zero, the initial two-byte read and its attempted acknowledgment agreed. The next two-byte read returned `00 20` in the real arm and `00 1f` in the comparison arm. This difference preceded the second policy-selected read. Both complete frames and all four receipts were checked. The enclosing game must account for the earlier wire difference even though both policy-selected reads and private deliveries agreed. The comparison used consecutive blocks encoding 5 and 0 on a fixed tape, then stopped with three bits left. [Stock-ceiling replay](../proof/response-token-budget/interval_local.py) · [Run record](../proof/response-token-budget/interval_local-evidence.json)

The environment can retain its own private coin, issued command, signal and poll together with each return. Its final test can depend on their correlation. An example with two tickets per arm has identical raw-return histograms, yet a test of the retained coin and its corresponding return accepts both tickets in one arm and neither in the other. The marked comparison keeps those variables in each arm's independent run and exposes only authorized signals and public wire returns to the host. A separate sufficient condition gives exact equality for the declared stopped tests when every pair of states related by the certificate has equal counts for each complete marked return and next state class, and the censored terminal ballots also match. Verifying that condition or bounding its failures across a deployment remains open. [Marked response experiment](../proof/response-token-budget/marked_response.rs) · [Equality criterion](../proof/response-token-budget/class_law.rs)

The host can also remember private strategy state across calls. In this version it selects the socket and submission control before it sees a fresh sizing word. After a return it may remember the word and the public bytes for its next decision. The environment retains its own choices and addressed returns. A checked two-call example produces identical first environment observations while the hosts remember different words and choose different second sockets. [Stateful host](../proof/response-token-budget/stateful_host.rs)

For a finite experiment with `n` tickets at each call, suppose that at every still-matched history with `j` calls left, at least `K(j)` tickets can be paired on the entire next observation. Then for any Boolean test that can stop by call `d`, the difference between the arms' acceptance probabilities is at most `1 − ∏ K(j)/nᵈ`, with the product over `j = 1,…,d`. Each arm runs on its own fresh tickets. The coverage certificate must account for the full marked return, including private delivery when the experiment exposes it. A header-only bound does not establish that coverage. [Finite-horizon bound](../proof/response-token-budget/horizon.rs)

A registered worker's cancellation or poll error can resolve one sizing decision before submission. When that result is disclosed under the configured policy and linked to the addressed producer, the executable adapter selects a zero-byte body. A game call then carries a ten-byte response record. A published header encodes ciphertext length 26. A silent return contributes no header bytes. The application records any independently addressed private delivery. For ordinary successful generation, the release still needs evidence of a permitted size signal arriving before the decision or a bound on the cost of its absence. [Disclosed poll adapter](../proof/response-token-budget/disclosed_poll.rs)

The committed call can retain its prior and final sessions, journals and word history in one certificate. Its fallback branch records precisely the word drawn by that call. A complete set of these calls, equally weighted across word values, supplies the comparison population used by the four-byte theorem. The covered cancellation keeps its original decision record and consumes no fallback word. [Single-call policy certificate](../proof/response-token-budget/proposal_ticket.rs)

One executable policy combines the registered worker's early signal with a public length table installed before the run. It checks the watch for the nominated socket before asking for a random word. A disclosed cancellation or error chooses zero and consumes no word. Otherwise it consumes one word and selects from the installed table, including when the caller withholds submission. Both paths pass the decision and the caller’s enable flag to the addressed application and retain its actual return and private poll. With the same installed table and the same disclosure decision, each word proposes the same length across runs. The uniform-word count applies before publication. Accuracy on ordinary responses still depends on the table describing the population that actually reaches the fallback under each admitted environment. [Combined sizing policy](../proof/response-token-budget/causal_proposal.rs)

In a local run of that combined policy, both sockets shared one installed table and one word source. The cancelled socket used zero words and published a 26-byte ciphertext. The stock socket consumed the predeclared word 21,845 and published a 31-byte ciphertext. Both frames, receipts and private statuses agreed with the source run on this schedule. [Combined policy replay](../proof/response-token-budget/proposal_local.py) · [Observed draw counts and returns](../proof/response-token-budget/proposal_local-evidence.json)

In the local registered-poll replay, each arm enrolled two sockets. The cancelled worker on socket 1 published a 26-byte ciphertext, whose header was read in two parts. After the receipt flushed, two calls on socket 0 withheld its own response and polled the private recipient on socket 1. That recipient received the cancellation exactly once, and neither poll submitted another response to the game. [Local registered-poll replay](../proof/response-token-budget/poll_local.py) · [Observed calls and bytes](../proof/response-token-budget/poll_local-evidence.json)

A second local replay exercised the compiled histogram with one count at rank 0 and two at rank 5. The executable assigned 21,845 words to rank 0 and 43,691 to rank 5. Two-socket sessions exercised both sides of the cutoff and a separately delivered cancellation while the stock response was withheld. [Compiled policy replay](../proof/response-token-budget/calibrated_local.py) · [Observed results](../proof/response-token-budget/calibrated_local-evidence.json)

Five controlled Qwen/Snow schedules exercised the public table with rank tickets `[0, 5, 5]`. Under common complete returns both arms proceeded to the second socket, where a separately addressed poll delivered the first socket's private record. Under common Quiet returns both stopped after the first socket. In the separately configured Quiet/normal case, only the arm that received the complete header continued. These are outcomes of declared schedules. The replay supplies no frequency for those schedules in production. [Adaptive local runs](../proof/response-token-budget/weighted_local.py) · [Observed commands and returns](../proof/response-token-budget/weighted_local-evidence.json)

The full-game checker replays the application graph and the 117-body stopped observation theorem before it checks the 326 bodies in the issued-game and concrete-observer proof. The independent model test uses the recorded development weights. The model test, game checker and registered-response checker below can run independently. [Application replay](../proof/shared-responder-v2/check_response_deadline.py) · [Stopped observation replay](../proof/shared-responder-v2/check_stopped_response_composition.py) · [Stopped observation record](../proof/shared-responder-v2/stopped-response-composition-evidence.json)

The retained-request checker rebuilds the transport graph by default and verifies its source trees, body counts and rejected change. Its optional `--continuity-work` path accepts only the exact archived compiler outputs. A fresh Verus build can serialize its source-file metadata in a different order, producing different cache hashes even with identical proof sources. [Transport qualification record](../proof/response-token-budget/continuity-evidence.json)

```bash
source scripts/env.sh
p=proof/shared-responder-v2
python3 -B "$p/check_stopped_response_game.py" > /tmp/stopped-response-game.json
cmp /tmp/stopped-response-game.json "$p/stopped-response-game-evidence.json"
python3 -B "$p/check_issued_trial_sampling.py" > /tmp/issued-trial-sampling.json
cmp /tmp/issued-trial-sampling.json "$p/issued-trial-sampling-evidence.json"
python3 -B proof/response-token-budget/check_poll_journal.py > /tmp/poll-journal.json
cmp /tmp/poll-journal.json proof/response-token-budget/poll-journal-evidence.json
python3 -B "$p/check_profiled_response_sessions.py" > /tmp/profiled-response-sessions.json
cmp /tmp/profiled-response-sessions.json "$p/profiled-response-sessions.json"
python3 -B proof/response-header-choice/check_registered.py > /tmp/registered-response-choice.json
cmp /tmp/registered-response-choice.json proof/response-header-choice/registered-evidence.json
python3 -B proof/response-token-budget/check.py > /tmp/response-token-budget.json
cmp /tmp/response-token-budget.json proof/response-token-budget/evidence.json
python3 -B proof/response-token-budget/local.py > /tmp/response-token-local.json
cmp /tmp/response-token-local.json proof/response-token-budget/local-evidence.json
python3 -B proof/response-token-budget/check_retained.py > /tmp/retained-request.json
cmp /tmp/retained-request.json proof/response-token-budget/retained-evidence.json
python3 -B proof/response-token-budget/deferred_local.py > /tmp/deferred-qwen.json
cmp /tmp/deferred-qwen.json proof/response-token-budget/deferred_local-evidence.json
python3 -B proof/response-token-budget/check_adaptive.py > /tmp/adaptive-response.json
cmp /tmp/adaptive-response.json proof/response-token-budget/adaptive-evidence.json
budget=proof/response-token-budget
# From /work in the proof environment, mount the qualified continuity cache at /continuity.
# Use empty writable /rqual and /qual output mounts. Rust compiler exports record source paths.
python3 -B "$budget/grant_ready.py" --continuity-work /continuity --work /rqual/work > /rqual/grant.json
cmp /rqual/grant.json "$budget/grant-ready-evidence.json"
python3 -B "$budget/provider_graph.py" --grant-work /rqual/work --work /qual/run2 > /qual/graph.json
cmp /qual/graph.json "$budget/provider-graph-evidence.json"
python3 -B proof/approved-issuer-transport/check.py /qual/run2/applications/admission/registered/owned/src > /qual/approved-transport.json
cmp /qual/approved-transport.json proof/approved-issuer-transport/evidence.json
python3 -B proof/approved-issuer-transport/local.py /qual/run2/applications/admission/registered/owned/src > /qual/transport-local.json
cmp /qual/transport-local.json proof/approved-issuer-transport/local-evidence.json
registered=/qual/run2/applications/admission/registered/owned/src
python3 -B proof/approved-issuer-delivery/check_delivery.py "$registered" > /qual/delivery.json
cmp /qual/delivery.json proof/approved-issuer-delivery/evidence.json
python3 -B proof/approved-issuer-delivery/local_delivery.py "$registered" > /qual/delivery-local.json
cmp /qual/delivery-local.json proof/approved-issuer-delivery/local-evidence.json
# Use an empty writable /custody output mount for the scheduler import graph.
python3 -B proof/approved-issuer-transport/graph.py --provider-work /qual/run2 --work /custody/work > /custody/graph.json
cmp /custody/graph.json proof/approved-issuer-transport/graph-evidence.json
python3 -B "$budget/provider_driver.py" --graph-work /qual/run2 > /qual/driver.json
cmp /qual/driver.json "$budget/provider-driver-evidence.json"
python3 -B "$budget/selected_provider_local.py" > /tmp/selected-provider.json
cmp /tmp/selected-provider.json "$budget/selected_provider_local-evidence.json"
python3 -B "$budget/four_setup_local.py" > /tmp/four-setup.json
cmp /tmp/four-setup.json "$budget/four_setup_local-evidence.json"
python3 -B proof/response-token-budget/weighted_local.py > /tmp/weighted-qwen.json
cmp /tmp/weighted-qwen.json proof/response-token-budget/weighted_local-evidence.json
python3 -B proof/response-token-budget/calibrated_local.py > /tmp/calibrated-qwen.json
cmp /tmp/calibrated-qwen.json proof/response-token-budget/calibrated_local-evidence.json
python3 -B proof/response-token-budget/poll_local.py > /tmp/registered-poll.json
cmp /tmp/registered-poll.json proof/response-token-budget/poll_local-evidence.json
python3 -B proof/response-token-budget/proposal_local.py > /tmp/combined-proposal.json
cmp /tmp/combined-proposal.json proof/response-token-budget/proposal_local-evidence.json
python3 -B proof/response-token-budget/check_fair_word.py > /tmp/fair-word.json
cmp /tmp/fair-word.json proof/response-token-budget/fair-word-evidence.json

python3 -B proof/response-token-budget/interval_local.py > /tmp/stock-interval.json
cmp /tmp/stock-interval.json proof/response-token-budget/interval_local-evidence.json
```

### Partial application reads and the service receipt

The framed dispatcher gives each client its own response reader and each
issued service context its own request and receipt readers. The host can
schedule entry to a read, transfer a fragment, and schedule the return
separately. Transferring the last byte leaves the read pending. Only a
successful return from the body read allows the dispatcher to use a packet.
A short failed read and an out-of-range header preserve the consumed prefix
and the source error class. Steps on one reader preserve the state of every
other reader. The source projection reconstructs the ordinary `read_frame`
calls at every terminal state. It also constructs a reader execution for
each possible returned source prefix at the application’s buffer capacities.
[Frame reader](../proof/shared-responder-v2/application_read.rs) · [Source projection](../proof/shared-responder-v2/application_read_projection.rs)

A service may read its receipt only after flushing its own response. Its
writer keeps the issued context, socket, earlier request grant and the game
reply that published this ciphertext. Those facts survive a client callback.
The verdict compares the received body with the service provider’s SHA-256
of that writer’s ciphertext. An oversized receipt, a short read or a
different digest can therefore fail on the service after the client has
already received its result. Successful private delivery also carries both
completed input frames for the original request and its response.
[Dispatch and receipt check](../proof/shared-responder-v2/application_input_steps.rs.in) · [Response origin](../proof/shared-responder-v2/application_read_origin.rs.in)

The local replay held one service in a partial request read while a second
client obtained its result and its service accepted the receipt. The first
read then failed. Further schedules exercised a matching digest, an altered
digest, an oversized receipt header, a failed service flush and a short
receipt header. A receipt from another completed client failed on the first
service and succeeded on its own. [Local comparison](../proof/shared-responder-v2/application_read_vectors.rs) · [Replay receipt](../proof/shared-responder-v2/application-reads-evidence.json)

The protected handler still has the private input and result in the
fixed-bit comparison. An exact ideal execution needs a causal source for the packet length and
private delivery through the functionality on the matching schedule. Joining
these I/O steps to private input, cancellation, external-client routes and
the actual scheduler, and bounding each discrepancy, remain open.
[Response length and private delivery](../proof/ideal-attestation/joint_header_callback_bound.md) · [Remaining proof obligations](APPLICATION-PROOF.md#remaining-proof-obligations)

### Choosing honest packet sizes before the session starts

A second executable dispatcher accepts two public body sizes at initialization.
For each honest request it clips the request choice to the authenticated cap
and builds the canonical request record. After the matching grant, it builds
the canonical response in the same way. The packet builder takes only the
public choice, direction and cap. The protected part still checks the true
submission, runs the selected producer and validates the true response against
the submitting client's ID. A successful receipt flush releases that response
to the client's installed port. A wrong size guess requires no notification
or change of destination. [Public packet builder](../proof/shared-responder-v2/socket_prediction.rs) · [Dispatcher construction](../proof/shared-responder-v2/stage_socket_prediction.py)

For an issued send in each dispatcher, the proof compares their actual game
arguments. The committed record equals the fixed-bit game's synthetic
plaintext exactly when the public choice after clipping yields the true record
length. Given the same directional Noise key, nonce zero and empty associated
data at those two seals, this condition is also necessary and sufficient for
equality of the complete corresponding frames. Equal response ciphertexts
give the same receipt digest. For each cut through the four response header
bytes, the proof gives the exact length of their common prefix. A host that
sees the whole write argument at entry gets all four bytes at that point.
On two completed calls with the same recipient, true request, checkpoint
bytes, workspace shape, cap and model status, the selected producers return
byte-identical private records even if the public frames differed.
[Publication, header and private-return theorems](../proof/shared-responder-v2/socket_comparison.rs)

The local replay changes private IDs, body lengths and completion status under
one fixed public choice and compares the actual Noise frames and receipts.
It also stops a response with ciphertext length 282 after each of zero through
four header bytes. Against a fixed-bit response of length 29, the first
difference is the third byte. All five stopped sessions withhold private
delivery. Separate selected-checkpoint calls compare the two private results
on success, rejection and cancellation. [Replay cases](../proof/shared-responder-v2/socket_prediction_vectors.rs) · [Verification receipt](../proof/shared-responder-v2/socket-prediction-evidence.json)

This strategy demonstrates a causal comparison without disclosing a private
size. Its discrepancy can be large when sizes vary. Applying the whole-run
bound requires one public strategy for the admitted input family, the
probability of the first observable discrepancy on the reached histories,
and correspondence for the scheduling of grants, cancellations, returns,
and leakage. The packet comparison also needs the reached key and primitive
premises above. A prior, authorized size observation could improve the
strategy in a deployment that supplies it in time. [Header calibration](../proof/ideal-attestation/header_deadline_mass.md) · [Public and private discrepancy bound](../proof/ideal-attestation/joint_header_callback_bound.md)

To reproduce the comparison with the documented checkpoint and pinned tools, run

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_socket_prediction.py --weights .tools/qwen3/weights.bf16 > /tmp/socket-prediction.json
cmp /tmp/socket-prediction.json proof/shared-responder-v2/socket-prediction-evidence.json
```

### From cancellation polls to the two private returns

The two V2 dispatchers now retain an erased observation from the selected
producer invocation. Each of the generator's four poll sites calls its
ordinary cancellation closure and records the boolean it returned. If input
validation rejects the request before generation, the observation is empty.
The private response carries the observation through the issued grant,
response read and receipt flush. The public packet builder receives the
same three inputs as before. [Producer and dispatcher staging](../proof/shared-responder-v2/stage_socket_polls.py)

Consider two calls that both return to the same recipient for the same true
request, approved checkpoint digest, workspace dimensions and response cap.
If the callbacks follow the same rule at every reached prefix of earlier
decisions, the theorem gives equal poll histories, equal model completions
and byte-identical addressed private records, or identifies two distinct
checkpoint byte strings with the approved digest. The rule can respond to
earlier decisions. If both invocations observe a cancellation, even at
different ordinals, both return the same ten-byte cancelled record. A private
record comparison can therefore use what each invocation actually observed.
[Paired return theorem](../proof/shared-responder-v2/socket_poll_comparison.rs) · [Stopping rule for ordinary callbacks](../proof/ideal-attestation/enrolled_callback.md)

The native comparison uses fresh selected producers and records each callback
at execution time. It exercises rejection before the first poll, generation
with all polls clear, cancellation at the first, middle and final polls, and a
cancellation scheduled past completion. It compares both the histories and
the private records. In the service, the closure polls the connected file
descriptor. Two independently scheduled sockets may observe different hangups
or errors, or a call may stop before returning. Relating those events and
their times to a common rule or charging the first difference still belongs
to the deployment comparison. [Native poll fixture](../proof/shared-responder-v2/socket_poll_vectors.py) · [Checked evidence](../proof/shared-responder-v2/socket-polls-evidence.json) · [Service cancellation source](../tee/nitro/src/bin/service.rs)

To replay the joint verification and the paired model runs, use

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_socket_polls.py --weights .tools/qwen3/weights.bf16 > /tmp/socket-polls.json
cmp /tmp/socket-polls.json proof/shared-responder-v2/socket-polls-evidence.json
```

### External peers on the application socket dispatcher

Both V2 application dispatchers retain the one-use writer returned by an
external responder flight. A write on its context exposes the next bytes of
the framed handshake reply. The four-byte header, 48-byte body and flush
each require a separate successful return. Failure at any of these stages
retires the writer. Once the flush succeeds, a protected operation can claim
the peer exactly once. A registered destination receives the peer for its
label. A public-model destination also requires a matching issued profile.
The proof identifies the issuance and responder call in the same run's raw
history, including the first flight, second flight and directional keys.
Operations on other contexts preserve the pending flight.
[Flight state and transitions](../proof/shared-responder-v2/external_flights.rs) · [Protected handoff contract](../proof/shared-responder-v2/external_socket.rs.in)

The local replay interleaves one honest Noise client and two external peers
in each dispatcher. The honest client receives its private record. A
registered external peer consumes its measured-enrollment test grant and a
public-model peer runs the selected checkpoint with scheduled cancellation.
All three finish their receipts. The external test port supplies deterministic
split keys and checks their directions with the existing test cipher. The
replay also checks failed output at all 53 prefix lengths. Actual worker
registration, the availability of these keys in the game, and the scheduling
of the request and private result remain obligations for the whole-run comparison.
[Mixed execution](../proof/shared-responder-v2/external_socket_vectors.rs.in) · [Verification receipt](../proof/shared-responder-v2/external-socket-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_external_socket.py --weights .tools/qwen3/weights.bf16 > /tmp/external-socket.json
cmp /tmp/external-socket.json proof/shared-responder-v2/external-socket-evidence.json
```

### Comparing external socket observations

The paired driver applies one write or return to the same external context in
the fixed-bit and public-size dispatchers. It requires a retained flight on both
sides at the same byte offset and write phase. The games, handlers, private
ports and keys can differ. A write exposes exactly the reached slice on each
side. Its observations agree if and only if those slices are equal. A return
reports the same acceptance on both sides and preserves the common offset.
Both operations preserve the other contexts' flights. These conclusions hold
through any sequence of such paired steps, including a stop before a differing
byte. The checked byte comparison identifies the first unequal byte of a
transferred slice. [Paired operations and byte comparison](../proof/shared-responder-v2/paired_external.rs)

At a protected handoff, the peer is available on only one side exactly when
both sockets have reached a successful flush and the two issued routes differ
in eligibility for their respective destinations. Each returned peer is linked
to its own issuing epoch and keys. The local replay interleaves four contexts.
It identifies the first changed byte at zero-based frame offset 11, exercises
one failed flush and one offer that qualifies for the public model on just
one side, and completes two receipts under distinct test keys for matching
public handshake bytes. Establishing the paired starting states and actions
from the two experiment schedules remains open.
[Paired socket replay](../proof/shared-responder-v2/paired_external_vectors.rs.in) · [Verification receipt](../proof/shared-responder-v2/paired-external-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_paired_external.py --weights .tools/qwen3/weights.bf16 > /tmp/paired-external.json
cmp /tmp/paired-external.json proof/shared-responder-v2/paired-external-evidence.json
```

### Invoking the registered handler on the request that arrived

A registered external socket can take a live enrollment ticket and ready
worker after its handshake flush. The continuation reads the complete framed
request and authenticates it with the receive key from that handshake. It
checks the owner label, session, both handshake flights, ciphertext and opened
request against the ticket. The ready worker must also belong to the matching
enrollment. A failed check leaves that worker available for its own request.
The operation takes ownership of the presented ticket on every return.
[Checks before private submission](../proof/shared-responder-v2/registered_packet_grant.rs.in)

The proof identifies exactly when a previously unused worker is consumed.
If its handler is called, the recorded invocation is for the authenticated
ticket's request body and occurs once. When the enrollment returns an
authorized record within the response limits, the writer seals that record
under this peer's send key, at nonce zero. The proof can inspect a copy of
the record that is erased from the executable. The same open and seal code
serves the earlier preissued-grant interface. A private submission can still
fail after an authorized invocation. [Request and response contract](../proof/shared-responder-v2/registered_submission.rs.in) · [Shared open and seal](../proof/shared-responder-v2/registered_packet.rs.in)

The replay in each dispatcher sends a fragmented request, runs the registered
handler, and checks the returned ciphertext and receipt. It records zero
handler calls for a short read, bad tag, altered request, wrong owner, wrong
first or second handshake flight, and a ticket presented to another worker.
That other worker subsequently completes its own ticket. These tests use the
measured enrollment fixture and deterministic test keys. The protected roster below supplies the worker on a registered connection.
The schedule of ticket delivery and the wall-clock observations remain open.
[Socket schedules](../proof/shared-responder-v2/registered_submission_vectors.rs.in) · [Measured enrollment cases](../proof/shared-responder-v2/registered_ticket_vectors.rs.in) · [Verification receipt](../proof/shared-responder-v2/registered-submission-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_registered_submission.py --weights .tools/qwen3/weights.bf16 > /tmp/registered-submission.json
cmp /tmp/registered-submission.json proof/shared-responder-v2/registered-submission-evidence.json
```

### Selecting the worker from the protected enrollment roster

Each V2 dispatcher can own a fixed roster and a row for each new offer it
returns. The row records the context from that issuance. Its slot number
stays on the protected interface. A protected `Connect` supplies an owner
for the row once. For a member, enrollment
assigns the roster's next attempt number and stores the measured service.
The handshake runs on that stored service. For a nonmember, the row records
the negative membership decision. A failed measured handshake or exhausted
member serial closes the row. A claim before private registration or before
the measured handshake starts leaves the row available for retry. The
handshake has exclusive access while it runs. The source contract describes
its return. Observations inside a blocked handshake remain open.

A claim on a registered row needs a successful socket flush, the same
responder public key and offer binding, and the same first and second
handshake flights. The resulting socket retains the exact worker from that
row through reads and private submission. Its answer method takes only the
primitive and the ticket. The caller has no worker parameter to substitute.
An early claim or a transcript mismatch preserves the enrollment and the
socket, including its write position. A nonmember can use the public model
only after flush and only if the issued offer matches the selected public
profile. Once a flushed public row has been checked, or a registered socket
has been released, the row is closed. Ordinary honest socket calls preserve
the roster and all of its rows.
[Protected roster and socket contracts](../proof/shared-responder-v2/protected_enrollment.rs.in)

The local replay interleaves eight external connections and an ordinary
honest client on the same dispatcher in each experiment. Two
workers receive identical handshake bytes for the same client and are
claimed in reverse order. Their distinct private handlers each record their
own invocation, and both receipts complete. The honest client receives its
own private record and the service accepts its receipt. Other cases cover a pending
enrollment after flush, repeated registration, a failed handshake, different
session bindings or flights, and an ineligible public profile. For the
registered cases the game replays a deterministic reference handshake while
the roster runs a measured worker with the same test inputs. A release
correspondence proof must identify one actual issuer and its retained keys
across those two source interfaces for the same epoch. The source
constructor accepts a protected roster and the protected operation supplies
the owner. Relating those inputs and their arrival times to the release
environment, including observations during a blocked call, remains open.
Noise NK authenticates the responder. The public handshake does not establish
the client's roster identity. [Enrollment assumptions](../proof/ideal-attestation/OWNED-SUBMISSION.md)
[Dispatcher schedules](../proof/shared-responder-v2/protected_enrollment_vectors.rs.in) · [Worker and receipt checks](../proof/shared-responder-v2/protected_worker_vectors.rs.in) · [Verification receipt](../proof/shared-responder-v2/protected-enrollment-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_protected_enrollment.py --weights .tools/qwen3/weights.bf16 > /tmp/protected-enrollment.json
cmp /tmp/protected-enrollment.json proof/shared-responder-v2/protected-enrollment-evidence.json
```

### One measured issuance for an enrolled worker

A source path can keep the measured responder that produced the enrolled
client's offer. It consumes the provisioned enrollment and calls the service's
`server::start` once. On the successful path the provider generates the key,
constructs the responder and issues evidence once. The pending offer owns
both the encoded bytes and that responder. Only a successful header write,
body write and flush release the handle that can process the first flight.
That handle consumes its own `Started` value. The resulting Noise channel
and the second flight remain together until the second frame also flushes.
An I/O failure can expose the entire frame and still withhold the handle.
[Single-issuer capabilities](../proof/shared-responder-v2/single_issuer.rs.in)

For a released worker, the proof identifies the evidence and deployment
encoded in the offer, the challenge binding, both handshake packets and
the two directional Noise keys derived by that responder. Its send and
receive directions are unused. The checker compares the erased service
functions with the production Rust bodies. The local replay compares the
original handshake and the split operation using the selected Snow primitives
and a counted test issuer. It compares the read, write and flush calls,
visible prefixes and private result. Cases include 215 offer write or flush
failures, 55 second-flight write or flush failures and every truncation of
the first frame. [Replay checker](../proof/shared-responder-v2/check_single_issuer.py) · [Functional cases](../proof/shared-responder-v2/single_issuer_vectors.rs.in) · [Verification receipt](../proof/shared-responder-v2/single-issuer-evidence.json)

This proof ends at the measured worker. The application-game comparison must
still consume that issuer's actual Context and ResponderFlight returns, keep
the worker pending through the public socket's flush, and account for each
observation once. It must also establish the private owner event for that
worker in both schedules.

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_single_issuer.py > /tmp/single-issuer.json
cmp /tmp/single-issuer.json proof/shared-responder-v2/single-issuer-evidence.json
```

### Testing the same issuer at the application's game ports

The local V2 fixture runs the enrolled service's issuance inside the admitted
`Context` call. The game receives the exact offer bytes and the fixture
retains the pending offer for the socket write. The addressed
`ResponderFlight` consumes that same responder and produces the second
packet. Two checked projections identify the public packets and preserve
the corresponding pending handles. Each host write reports the number
of bytes transferred and whether the call succeeded. The socket records
that prefix and the flush result. In the fixture a registered worker becomes
available only after the external socket's successful flush.
[Packet projections](../proof/shared-responder-v2/issuer_game_packets.rs.in) · [Native port and socket adapter](../proof/shared-responder-v2/issuer_game_fixture.rs)

The registered client knows its own test scalar and derives the directional
keys using the responder's two public points. This supplies the protected
external-key return in the game fixture. The tests use the production Snow
primitives and a counted software evidence provider. Across 61 schedules in
each dispatcher they cover a valid private response and receipt, a changed
receipt, reversed keys, malformed input, a protected game return and
write failures that expose the entire second header or body. A separate
run refuses one issuance, then opens two identical public handshakes.
The returned contexts are 1 and 2, and the protected slots are 0 and 1.
Reverse-order claims deliver the responses from the correct private workers.
[Functional schedules](../proof/shared-responder-v2/issuer_game_vectors.rs.in) · [Verification and replay receipt](../proof/shared-responder-v2/joined-issuer-evidence.json)

The native adapter is installed only in the test builds. It directly
coordinates the pending values and protected roster rows. The returned-write
proof below covers the measured writer and the installer's checks. The
external-key return, registration and pending callback state still need to
be related to each admissible client and schedule.

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_joined_issuer.py --weights .tools/qwen3/weights.bf16 > /tmp/joined-issuer.json
cmp /tmp/joined-issuer.json proof/shared-responder-v2/joined-issuer-evidence.json
```

### Recording each returned write on the registered socket

For each of the two V2 dispatchers, the checked write operation takes the
addressed external flight, its current header or body, the transferred byte
count and the host's return flag. It advances the offset by exactly that
count and returns the corresponding bytes. A successful header enables the
body, and a successful body enables the flush. A failed write makes the
flight terminal even when all requested bytes crossed the boundary. Only a
successful flush moves the flight to `Flushed`. Each operation preserves the
origin, the other external flights, the client seats and the game history.
[Returned-write proof](../proof/shared-responder-v2/returned_socket_write.rs)

The checked writer consumes the one pending measured second flight. Its I/O
adapter updates the addressed application immediately after each host return
and before the next host call. At return, the flight's offset equals the
total visible prefix length. The returned worker is precisely the pending
worker, and it is available exactly when both writes and the flush succeeded.
The measured frame writer and seven other service functions retain the
same executable Rust bodies under proof erasure. The local game fixture
calls this writer on the public body taken from its pending handle.
[Measured socket writer](../proof/shared-responder-v2/returned_socket_write.rs) · [Replay and controls](../proof/shared-responder-v2/check_returned_socket_write.py)

The private installer then looks up the closed slot's context, compares the
flushed flight's session and both handshake messages with the worker, and
stores the worker in that slot. Every other roster row retains its previous
state. A failed check leaves the entire registry unchanged. The installer
requires the worker's membership, handler readiness and enrollment serial
to have already been established. [Installer](../proof/shared-responder-v2/install_flushed.rs.in)

A second checked source path borrows this dispatcher's actual roster for
allocation and certification. Each enrollment creates a one-use seat for
its context, owner and attempt. The offer, first flight and completed second
flight retain the same challenge, service configuration, handler and attempt.
Certification checks the seat against the completed worker and the roster's
current membership and serial. In a separate probe, two issuances share the
owner, context and challenge. Both correct seats certify in reverse order,
and swapping the seats causes both certifications to fail. Rust enforces
the scope of each borrow and prevents a single factory from creating two
independent loans.
[Scoped issuer](../proof/shared-responder-v2/scoped_issuer_rows.rs.in) · [Application roster borrow](../proof/shared-responder-v2/issuer_parts.rs.in) · [Same-owner replay](../proof/shared-responder-v2/roster_loan_vectors.rs.in) · [Verification receipt](../proof/shared-responder-v2/returned-socket-write-evidence.json)

The two proof paths still need a whole-run connection. In the application
replay, the callback retains the pending handle and supplies the initial
socket and worker to the writer and installer. In the roster proof, the
caller supplies the context at issuance and receives an opaque certificate.
The remaining argument must take that context from the admitted game call,
carry the certificate to that slot's installation, and account for visible
bytes and private events while a host operation is blocked.

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_returned_socket_write.py --weights .tools/qwen3/weights.bf16 > /tmp/returned-socket-write.json
cmp /tmp/returned-socket-write.json proof/shared-responder-v2/returned-socket-write-evidence.json
```

### Checking the admitted call and the registered socket

The game-port adapter reads the address, cursor, challenge and Noise message
from the raw submission it received. Its Context check converts a one-based
replica to a local context, including the largest representable context,
and checks the expected preceding responder cursor. Its ResponderFlight
check requires session 1 and an exact 32-byte point and 16-byte tag. On a
faithful submission, the admitted fields identify the underlying game call
and payload. The checked typed operations carry those fields into the scoped
responder's issuance and handshake. The local game callback exercises the
same admission and uses the fields returned by the checked accessors.
[Raw admission and typed operations](../proof/shared-responder-v2/issuer_submission.rs) · [Admission cases](../proof/shared-responder-v2/issuer_submission_vectors.rs)

The registered writer checks the closed slot and context, the live roster's
member bit and attempt limit, and the issued session and both handshake
messages before writing. An inadmissible pair consumes the supplied pending
handle, preserves the application and host, and produces no I/O. An admissible
pair runs the measured writer on that external socket. Success installs the
same worker in the slot. Failure retains the exact transferred prefix and
leaves the worker unavailable. The proof assumes the handler is ready. When
two runs share an owner label and public handshake, the caller must still
establish which roster allocated the bare pending handle.
[Guarded publication](../proof/shared-responder-v2/guarded_publish_app.rs.in) · [Pending worker check](../proof/shared-responder-v2/guarded_publish_boundary.rs.in)

There is also a checked handoff for a one-use seat allocated from the same
protected roster. Reservation records the actual slot and context as it
closes the Waiting row. Certification ties the completed worker to that seat.
A premature claim returns the original certificate for a retry. On a matching
flushed external socket the claim takes the issued peer together with the
opaque worker certificate. This path preserves all other flights. A separate
test stages the public game replies, performs the real handshake, and attempts
a claim between physical flush and delivery of its successful return to the
application. The retry succeeds on the external branch. A protected game
return keeps the external worker unavailable.
[Certified socket](../proof/shared-responder-v2/source_seat_socket.rs.in) · [Delayed flush replay](../proof/shared-responder-v2/source_seat_vectors.rs.in)

For the same 48-byte flight and a common host strategy, any two admitted
completed publications have the same write and flush calls, transferred
prefixes and installation result. The strategy may choose its next return
from the current write argument and prior returned operations. This covers
full-byte writes that report failure. Applying the result to an interleaved
deployment requires the strategy's inputs to account for the environment's
other observations and its timing.
[Paired returned-flight theorem](../proof/shared-responder-v2/paired_measured_flight.rs.in)

The first replay checks the admission, guarded writer and delayed claim
individually. The registered-client replay below also drives issuance,
handshake and application traffic through the same callback.
[Admission checker](../proof/shared-responder-v2/check_socket_origin.py) · [Verification receipt](../proof/shared-responder-v2/socket-origin-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_socket_origin.py --weights .tools/qwen3/weights.bf16 > /tmp/socket-origin.json
cmp /tmp/socket-origin.json proof/shared-responder-v2/socket-origin-evidence.json
```

### From the registered issuer callback to the service receipt

In the local application, the game sends its raw Context and ResponderFlight
requests to a mailbox that holds the measured capabilities. The admitted
Context request supplies the challenge to the actual issuer. The game can
retrieve the resulting seat and writer once, by matching the context and
advertised offer bytes. The admitted ResponderFlight supplies the first
Noise message to that same offered responder. The mailbox retains the
pending second flight for its addressed context. Both application variants
append their roster slot from the scheduler's actual Context return.
[Checked mailbox](../proof/shared-responder-v2/issuer_mailbox.rs) · [Allocation from the scheduler return](../proof/shared-responder-v2/issuer_issue_slot.rs.in)

A registered external client receives an initiator from the same roster
loan as its seat. Starting it checks the owner and attempt. Completing it
checks the context, public key and complete first flight, then authenticates
the second flight with the selected Noise initiator. The two key values supplied
to the game's external-peer operation are the sending and receiving keys
of that client's established channel. The client uses that same channel
to seal its request. For a measured server channel with the same session and
both flights, the proof derives equality of the reciprocal traffic keys from
the two successful exchanges. It assumes 32-byte public points for 32-byte
scalars and agreement of the two successful Diffie–Hellman evaluations. It
requires no server secret as an input to the client's key operation.
[Registered client](../proof/shared-responder-v2/registered_external_client.rs.in) · [Noise split agreement](../proof/shared-responder-v2/registered_client_agreement.rs.in)

After the second-flight flush return, the claimed socket opens its received
request and presents it to the worker inside the certificate. A partial
frame, a failed authentication or a mismatched ticket prevents invocation.
A successful response identifies the exact handler call, the authenticated
request and the response ciphertext. Its writer and receipt retain the
issuing slot, context and run lifetime. The receipt accepts the digest of
that writer's ciphertext after the complete response write and successful
flush. A negative receipt can therefore follow a completed handler call.
[Certified socket](../proof/shared-responder-v2/certified_answer.rs.in) · [Response and receipt](../proof/shared-responder-v2/certified_peer.rs.in)

Both application variants exercise refusals, overlapping attempts by one
owner, a stopped write and a delayed flush return. In separate runs they use
repeated test coins and fresh independent Noise randomness. Two clients
finish in reverse order, authenticate their own worker's response and
return its digest. Another test submits an authentic ciphertext for different
request contents alongside the original ticket and checks that the handler
receives no call. [Live callback](../proof/shared-responder-v2/live_mailbox.rs) · [Interleaved replay](../proof/shared-responder-v2/live_mailbox_vectors.rs.in) · [Request rejection cases](../proof/shared-responder-v2/answer_cases.rs.in)

The test callback passes the complete generated second flight to its registered
client before the host writes it. A stopped write can therefore leave a completed
test client while the worker remains unclaimable. The release proof must identify
who is authorized to see those bytes at that cut, or show how to delay the key
decision until the peer has received enough bytes without changing observable
events. The tested driver uses ordinary Rust to schedule the callbacks. The next
section checks its storage for multiple outstanding rows. The proof checks individual mailbox operations,
the certified handler and the client key derivation. Relating all reached
events, their order, partial observations and costs to *both* experiments
remains open. The ticket interface checks the exact owner, attempt, session,
flights, ciphertext and request at the handler boundary. A deployment must
also identify which private party supplied the ticket at that cut.
[Combined checker](../proof/shared-responder-v2/check_certified_application.py) · [Verification receipt](../proof/shared-responder-v2/certified-application-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_certified_application.py --weights .tools/qwen3/weights.bf16 > /tmp/certified-application.json
cmp /tmp/certified-application.json proof/shared-responder-v2/certified-application-evidence.json
```

### Preserving other sessions and identifying the registered client

Each application keeps its outstanding registered handshakes in a checked
slot vector. Appending a slot preserves every existing entry. Taking an
offer or pending write lends the caller one slot for that operation. An
accepted successor must match the retained seat, issuing context and
worker label. Abandoning the operation leaves that slot closed. A claim
attempt before the scheduler reports a successful flush restores the same
certificate and pending flag. A future slot or repeated operation leaves
all other entries intact. These are properties of the storage used by the
local dispatcher for any number of rows.
[Slot transitions](../proof/shared-responder-v2/live_row_store.rs) · [Seat and worker checks](../proof/shared-responder-v2/live_row_identity.rs.in)

The registered callback constructs the game's actual Context and Second
replies. The source of the second reply includes the public key from the
offer that was successfully written, the submitted first flight and the
measured responder's second flight. Interpreting that reply against the raw
call recovers the addressed public frame and the protected or released-key
outcome. An external client can now prove when it will finish. For a matching
context, key and first flight it succeeds exactly when the Noise reader
accepts the second flight. For a genuine matching responder, the proof derives
acceptance under the stated Diffie–Hellman, hash-width and authenticated
encryption correctness laws. The raw reply proof preserves the split decision
supplied by the private caller. [Reply constructors](../proof/shared-responder-v2/issuer_replies.rs) · [Initiator success rule](../proof/shared-responder-v2/registered_client_completion.rs.in) · [Cryptographic correctness conditions](../proof/shared-responder-v2/registered_client_acceptance.rs.in)

The separate CryptoVerif check identifies when the issued V2 game chooses a
protected reply. At the responder input, the game tests for an earlier successful
honest first-flight publication in the same context with the same projected
public point. The projection maps an X25519 public point to its cofactor class.
The protected output has such a prior publication. Both statements hold in
the shared game and its two fixed-bit versions, with no extra probability term.
The check retains the original one-use responder gate. This membership test
ignores the first-flight tag. It identifies a class of public points and
supplies no authority to invoke a particular private worker.
[Issued-game membership checker](../proof/shared-responder-v2/check_issued_membership.py) · [CryptoVerif results](../proof/shared-responder-v2/issued-membership-evidence.json)

On the registered route, the client and its request ticket carry the issuing
roster's lifetime through to the socket's handler. The socket also checks the
ticket's context before using it. Two separately created rosters can allocate
the same owner and attempt and generate byte-identical ciphertext with fixed
test coins. The replay compiles and runs those separate calls, then confirms
the Rust compiler rejects passing the tickets as if they came from one
roster. The ordinary ticket route remains available for its separately
specified callers. [Scoped ticket](../proof/shared-responder-v2/external_ticket.rs.in) · [Independent-loan replay](../proof/shared-responder-v2/external_ticket_vectors.rs.in)

The source proof identifies which client keys authorize the result once the
second flight is available. The timing of giving that complete flight to the
registered test client still belongs to the deployment and experiment comparison.
The driver schedules the physical calls in ordinary Rust. A proof for
the whole experiment must identify its actual Connect and private delivery
events, justify what the simulator knows when a response header is due,
and account for observable cuts and resource use between these returned
operations. The native replays use development issuers. The source results
do not establish the production platform and release assumptions.
[Registered dispatcher checker](../proof/shared-responder-v2/check_registered_dispatch.py) · [Verification receipt](../proof/shared-responder-v2/registered-dispatch-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_registered_dispatch.py --weights .tools/qwen3/weights.bf16 > /tmp/registered-dispatch.json
cmp /tmp/registered-dispatch.json proof/shared-responder-v2/registered-dispatch-evidence.json
```

### First-flight classification and the registered socket flush

When the issued port accepts a responder's first packet, its callback can read
the sequence of earlier game calls and normalized answers. The history stores
the context and public point of each successful honest first-flight output.
A missing or malformed output adds no point. The lookup compares the projected
public points in the same context and retains the entire submitted 48-byte
packet for the Noise responder. This distinction matters when two packets
have different authentication tags. The membership decision can agree while
the responder still authenticates each packet separately.
[History and lookup proof](../proof/shared-responder-v2/first_publications.rs) · [Issued-game correspondence](../proof/shared-responder-v2/issued-membership-evidence.json)

On a match, a successful measured response returns the protected second flight
without requesting either transport key. On a miss, the registered route asks
for the initiator retained for that context. It releases keys only if that
initiator finishes the matching Noise handshake. An unavailable initiator
produces no external reply on this route. The ordinary native fixture uses
Dalek to multiply the wire point by eight. The existing HOL proof identifies
the four-bit ladder and table membership at the field level over all wire
encodings, including noncanonical inputs and twist points. A separate replay
ties both application fixtures to the same four-bit Dalek call and locked
crate as that proof. Its extracted field program charges 270 squarings,
36 multiplications, 16 additions and 16 subtractions per projection. The
remaining implementation step connects the selected decoder, field operations,
conditional swaps and byte encoding to that theorem while retaining the
original received bytes for the Noise transcript. [Cofactor class](../proof/public-key-sampling/PUBLIC-CLASS.md) · [Provider source and field theorem](../proof/public-key-sampling/PROVIDER-LADDER.md) · [V2 provider binding](../proof/shared-responder-v2/classified-projection-evidence.json) · [Classified reply and registered completion](../proof/shared-responder-v2/classified_reply.rs) · [Two-application replay](../proof/shared-responder-v2/classified_callback_vectors.rs.in)

The lookup also records how often it calls the projection provider. Each
lookup projects the submitted point once and each visited point from the
same context once. A miss visits every stored row. For any collection of up
to *Q* recorded lookups, each preceded by at most *H* honest first flights,
the total is at most *Q(H + 1)* direct projections. A fixture with an
independently counted test projection makes 19 calls across 15 port submissions.
A whole-run cost bound must account for every lookup and for the time and
other observable work of the provider, storage and host. [Counting argument](../proof/shared-responder-v2/first_publications.rs) · [Counted fixture](../proof/shared-responder-v2/history_vectors.rs)

For an external second flight, the checked writer verifies the row, context,
seat and pending worker before its first host call. It accounts for the prefix
the host reports as transferred. Only a successful header write, body write
and flush can produce a one-use acknowledgment for that row and run. A delayed
return stores it with the completed worker. Applying it advances the matching
socket to the flushed state and permits a later claim. Failure can expose
all 52 bytes and still leave the worker unclaimable. The host's reported byte
counts and success flags are explicit premises of this result.
[Guarded writer](../proof/shared-responder-v2/publish_row.rs.in) · [Flush acknowledgment](../proof/shared-responder-v2/scoped_publication.rs.in) · [Row transition](../proof/shared-responder-v2/observe_row.rs.in)

Both application fixtures include a case where the honest game has returned a
first flight and its socket stops after three header bytes. An independent
sender using the same test coins can already submit the matching packet.
The protected reply succeeds and neither key is released by the callback.
That case distinguishes the port's history from what the host could have
read from the socket at that instant. The registered-client fixture also
receives a complete generated second flight before its physical write.
The local dispatcher connects the checked operations in ordinary Rust. Its
execution leaves open who can obtain this information at each cut in the
two experiments. Arbitrary external initiators, delivery to private
owners, public response lengths at their deadlines and the joint observation
and resource bound remain obligations for the whole-run theorem.
[Replay checker](../proof/shared-responder-v2/check_classified_dispatch.py) · [Verification receipt](../proof/shared-responder-v2/classified-dispatch-evidence.json)

The remaining timing and authorization proof has three steps.

1. At each callback, partial write, peer read and successful flush, record
   which party has which bytes using the actual two socket endpoints. Check
   the same prefixes when either party stops. The selected client already
   has a proof for EOF at every proper prefix of its 52-byte second frame.
   The registered reader below connects the receive cursor to its retained
   initiator. On a valid full frame it can finish even if the service's later
   flush fails. The worker's claim still requires its own successful flush
   acknowledgment. Applying this result to a deployment requires the actual
   peer reads and the physical writer to refer to the same addressed stream.
   [Native client stop proof](../proof/native-partial-handshake-stop/README.md) · [Two-owner TCP replay](../proof/causal-tcp-flight/README.md) · [First-flight scheduling](../proof/noise-packets/FLIGHT-SESSIONS.md)
2. At those cuts, derive each permitted private operation from the experiment's
   existing authority. Cover a registered initiator, an honest first-flight
   replay and a valid independent external peer. Where an external peer retains
   its own secrets, its ordinary public behavior must be simulated through
   the allowed interface. If the reduction needs the keys synchronously at
   the earlier callback, identify their authorized source at that instant or
   prove that delaying the decision preserves the experiment's observations.
3. Compose the resulting transitions with the private request, response and
   receipt. At every public header deadline identify the permitted information
   that determines its bytes, or bound the probability of a mismatch. Include
   the cost of reaching that deadline and of stopped runs in a single bound
   for the two complete experiments.

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_classified_dispatch.py --weights .tools/qwen3/weights.bf16 > /tmp/classified-dispatch.json
cmp /tmp/classified-dispatch.json proof/shared-responder-v2/classified-dispatch-evidence.json
python3 -B proof/shared-responder-v2/check_classified_projection.py > /tmp/classified-projection.json
cmp /tmp/classified-projection.json proof/shared-responder-v2/classified-projection-evidence.json
```

### What the registered peer knows when the writer returns

The registered writer can return a public record containing its context and
exactly the bytes that its host reported transferring. A refused operation
returns an empty prefix. The ordinary writer supplies the count through its
existing transfer cursor. A peer in a separately enrolled execution can attach
its own retained Noise initiator to the record for its context. Each read then
consumes only the next bytes of that record, up to the frame demand and the
chosen read quota. The reader may remain blocked or stop at any proper prefix.
It can complete once, on its own full, authentic second flight. The sender's
flush result never enters that decision. [Writer record](../proof/shared-responder-v2/published_peer_prefix.rs.in) · [Quota and address checks](../proof/shared-responder-v2/peer_transport.rs) · [Peer completion](../proof/shared-responder-v2/registered_peer_reader.rs)

The issued game returns private transport keys on its external branch at the
earlier responder callback. The returned public wire frame contains the
second Noise packet. Two relay schedules can produce identical service calls,
bytes and flush results while forwarding different amounts to the peer.
At all 52 proper prefixes the peer is still missing part of the frame. The
same service record can therefore accompany either a pending peer or a peer
that has authenticated the full packet. This holds for a failed final flush
as well as a successful one. Given a common measured handshake transcript
and the existing Diffie–Hellman agreement premise, the two completed clients
derive the same directional keys. [Issued-game cut](../proof/shared-responder-v2/issued_delivery_cut.rs) · [Reader and key agreement](../proof/shared-responder-v2/registered_delivery_observation.rs)

For a fixed random tape and a proposed set of legal histories, an exact
synchronous key decision can be a function of the caller's permitted view
only if all histories with that view give the same decision. The converse
gives a mathematical function on those views. A simulator must still implement
an efficient function using its authorized inputs, or show that postponing the
private use preserves each observable event. The local synchronous callback
can retain its completed client before the first write. The next comparison
must follow its first use through an interleaved schedule, including a stop
between that callback and the write. Applying the result to every reachable
history and to an arbitrary external peer remains open.
[Cut checker](../proof/shared-responder-v2/check_issued_delivery_cut.py) · [Cut evidence](../proof/shared-responder-v2/issued-delivery-cut-evidence.json)

Both local application variants exercise every offset from 0 through 52 for
the server write, the peer read and the addressed transport. The paired
registered test uses equal development coins in two independent enrollments.
Only the first answers the synchronous callback. The other receives the
public record and authenticates the reference ciphertext after full delivery.
Additional cases change the tag, exchange two sessions, and fail the body
write or flush after the full frame has crossed the writer. These are software
fixtures. Their observation times, input distributions and development issuer
do not establish the production scheduling and platform assumptions.
[Native cases](../proof/shared-responder-v2/peer_delivery_vectors.rs.in) · [Verification receipt](../proof/shared-responder-v2/peer-delivery-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_issued_delivery_cut.py --weights .tools/qwen3/weights.bf16 > /tmp/issued-delivery-cut.json
cmp /tmp/issued-delivery-cut.json proof/shared-responder-v2/issued-delivery-cut-evidence.json
python3 -B proof/shared-responder-v2/check_peer_delivery.py --weights .tools/qwen3/weights.bf16 > /tmp/peer-delivery.json
cmp /tmp/peer-delivery.json proof/shared-responder-v2/peer-delivery-evidence.json
```

### First use of a registered responder and its delivered request

Starting at a reached table of external flights, the comparison gives the observer its own prior public transcript in each experiment. For each context, a public cursor holds the 48-byte second flight, its write offset and phase. The checked application executes the addressed byte, return or claim operation. The other side computes its observation from the cursor. For any fixed observer tape and finite step budget, the transcripts agree through interleaved writes, unsuccessful claims, pauses and stops. The proof preserves the other rows. It stops before a claim on a flushed row can consult the registered route, before a write to an unrepresented context can reach a protected worker, or when the observer selects another operation. A successful flush alone establishes no owner or private authority. [Public cursor](../proof/shared-responder-v2/public_second_writer.rs) · [Application comparison](../proof/shared-responder-v2/adaptive_first_use.rs)

For an enrolled peer, the deferred path checks the actual raw responder submission against the game port’s normalized first-flight history. A prior honest publication leaves the protected reply in place. On an authenticated miss, it retains the original measured worker and returns the public second flight. The addressed writer exposes the bytes its transport reports transferring. The peer can seal a request only after receiving and authenticating the entire second frame. If a failed write transfers all 52 bytes, the peer may seal its request while the service holds no certificate. The successful service route requires its own completed write and the matching roster seat. [Classified write and physical prefix](../proof/shared-responder-v2/deferred_delivery.rs) · [Peer request](../proof/shared-responder-v2/deferred_ticket.rs.in)

The service reads the request from its stream and invokes the registered handler only for the matching ticket, owner, session and authenticated record. On the checked return order, the client reads the ciphertext from its own stream, authenticates the reply, and returns the private record after its receipt flush succeeds. The service separately reads the SHA-256 receipt for the response it sent. A failed client flush can still transfer a complete receipt, so the service can accept while the client releases nothing. The digest identifies the ciphertext. Stream attribution and custody are assumptions at this boundary. [Registered response and receipt](../proof/shared-responder-v2/registered_receipt.rs.in) · [Composed exchange](../proof/shared-responder-v2/registered_exchange.rs)

The checked local composition uses two protected capabilities. The registered ticket carries the submitting record and client channel, and the certificate carries the service worker. Only framed bytes cross the modeled host streams. Relating those local capabilities to separately executing parties requires a custody argument. The original issued game still deposits its two private keys when the responder call returns. Whole-experiment equivalence requires connecting admission to the public comparison, accounting for the private deposit, resuming at every routing boundary with the authority available there, and handling stops while a host or private callback is pending. An arbitrary external peer may hold its own coins without supplying a registered initiator to the simulator. The measured public prefix grants access only to its documented handshake operations. [Issued game and deferred request](../proof/shared-responder-v2/deferred_registered_bridge.rs) · [Replay evidence](../proof/shared-responder-v2/deferred-application-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_deferred_application.py --weights .tools/qwen3/weights.bf16 > /tmp/deferred-application.json
cmp /tmp/deferred-application.json proof/shared-responder-v2/deferred-application-evidence.json
```

### Separate client and service custody on the application stream

The registered client retains its post-request Noise channel, expected identifier and response limit. The limit comes from the enrolled epoch. The service retains its own measured channel and handler. It reads the actual request frame and calls the ordinary service routine on the authenticated record. Each participant writes to its own stream. The service receives ciphertext through that stream without receiving a private client ticket, channel, or copy of the submitted plaintext. The client authenticates the response from its stream with its own channel. [Client and receipt](../proof/shared-responder-v2/separate_client.rs.in) · [Service and handler](../proof/shared-responder-v2/separate_service.rs.in)

The source comparison starts at a matched enrolled address, issued session and transcript. Under Diffie–Hellman agreement, 32-byte hash outputs, and first-use authenticated-encryption correctness for bounded records, the separately held channels have reciprocal keys. A service invocation on the ciphertext actually sent by the client uses exactly the submitted body. A client delivery on the ciphertext actually emitted for that request returns the handler’s authorized response. If either accepted record differs from its paired record, the comparison identifies a different ciphertext accepted by that recipient under its actual directional key. This is an alternative that an external party holding a traffic key can deliberately select. Assigning negligible probability to it would require an independent origin and adversary argument. [Record correspondence and composed schedule](../proof/shared-responder-v2/separate_record_origin.rs)

The composed schedule runs the service after the client’s request write returns and runs the client reader after the service’s response write returns. Each acts on bytes from its own stream, even after a reported failure at the other endpoint. A failed client request flush can leave a complete request for the service, a failed server response flush can leave a valid response for the client, and a failed client receipt flush can leave a complete digest for the service. The service can accept that digest even when the client withholds its private result. The service checks the digest against the ciphertext it actually emitted. Anyone with that ciphertext can compute the digest. The registered route still needs a causal admission and scheduling argument for arbitrary peers, pending calls, private stops and the rest of the application. [Connected stream cases](../proof/shared-responder-v2/separate_round_vectors.rs.in) · [Verification receipt](../proof/shared-responder-v2/separate-endpoints-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_separate_endpoints.py --weights .tools/qwen3/weights.bf16 > /tmp/separate-endpoints.json
cmp /tmp/separate-endpoints.json proof/shared-responder-v2/separate-endpoints-evidence.json
```

### An external peer that keeps its own Noise keys

For an addressed first flight, the comparison submits the same public bytes independently to the issued game and to the measured responder. On an accepted first whose public key class is absent from the earlier honest publications, the game's external branch returns the second packet and a private status to its reduction. The proof interprets the opaque `Leak` function as a one-byte tag followed by two 32-byte keys in receive/send order. The status occupies 65 bytes for each successful external reply and one byte for a protected reply. Its checked decoder retains the external result in the program selected before the submission. The live V2 resource continues to expose its ordinary public wire operations. [Issued-game decoder](../proof/shared-responder-v2/opaque_challenger.rs) · [Program and handoff](../proof/shared-responder-v2/opaque_program.rs.in)

The source proof records the measured responder's actual static and ephemeral DH operands in erased state. It evaluates the two DH steps, first-message authentication, second-message encryption and final HKDF split on that invocation's own inputs. Under the game's concrete primitive interpretation and paired responder coins, its external tuple therefore selects the same receive and send operations as the measured worker. The peer can keep its entire state. A miss in the honest-publication table supplies a game classification. Authorization to route an application call to a handler still comes from the enclosing experiment. [Responder origins and paired submission](../proof/shared-responder-v2/responder_origin.rs)

At each returned second-flight write, the comparison accounts for the header, body and flush. A failure may leave all 52 bytes on the stream. The application can consume the worker only after a successful flush. The two services then read their own sockets. Equal received bytes give equal framing, authentication, handler input, and counts of opens and seals, including an attempted open that fails. For a valid external request, agreement of the selected handlers' output and completion gives the same response record and ciphertext. Equal transfer counts and return flags then give the same emitted prefix and receipt expectation. Each service separately checks its later receipt. An external peer can deliberately send valid traffic under its own keys. [Physical write](../proof/shared-responder-v2/external_write_return.rs) · [Service comparison](../proof/shared-responder-v2/opaque_service_comparison.rs) · [Returned exchange](../proof/shared-responder-v2/external_round.rs)

The native replay uses an independent Snow initiator with development coins and a test issuer. Its 206 paired schedules cover every prefix of the chosen second, request, response and receipt frames, along with authenticated and malformed records and failed writes. Applying the local comparison to V2 still requires an online route to the approved model and the decisions available at each cancellation poll, equality or a bound at every pending or private observation, and an instantiation of the cryptographic and platform laws for the selected release. [Standalone peer](../proof/shared-responder-v2/opaque_peer_vectors.rs.in) · [Verification receipt](../proof/shared-responder-v2/external-responder-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_external_responder.py --weights .tools/qwen3/weights.bf16 > /tmp/external-responder.json
cmp /tmp/external-responder.json proof/shared-responder-v2/external-responder-evidence.json
```

### Running the issued public model for an unregistered peer

The anonymous route looks up the issued epoch by the address on the incoming first flight. If that epoch carries the selected model, the route checks the immutable checkpoint and builds its handler before submitting the first flight to the existing game port. Only a returned external flight with its own pending record can install that handler. The route preserves the public second flight and its ordinary writer when the profile is ineligible. It attributes no private client to the peer. A permitted first flight can consume model preparation time and memory even when its later reply yields no service. Those costs belong to the run that attempted the preparation. [Issuance and routing](../proof/shared-responder-v2/anonymous_route.rs.in) · [Selected handler constructor](../proof/shared-responder-v2/anonymous_selected.rs)

For the two returned services, the proof ties the measured offer to the issued epoch, the approved Qwen checkpoint digest, and the limits of 16,392 request bytes and 61,440 response body bytes. Given matching transport directions and model buffer shapes, each service reads from its own stream. When both read the same input, the response record and attempted ciphertext agree, or the proof identifies distinct checkpoint bytes with the same approved digest, or it locates the first poll where the two invoked handlers returned different cancellation decisions after identical earlier decisions. Equal write counts and success flags then give equal wire prefixes, terminal status and receipt expectations on the agreement arm. The poll witness uses the histories after return. A simulator would still need the addressed decision by the time each poll runs. [Returned model comparison](../proof/shared-responder-v2/opaque_selected_records.rs.in) · [First differing poll](../proof/shared-responder-v2/selected_poll_origin.rs.in)

The joined comparison submits the same first flight to the persistent game and the measured mailbox. It looks up the model's offer at its earlier position in that game's journal and takes the private response from the newly returned entry. If that response encodes the measured responder's Noise calculation, the proof derives both traffic keys in their correct directions. The public second flight alone cannot establish their values. The physical write releases the two services only after the flush succeeds. On failure, each application's input stream is untouched, even if the peer received the whole second flight. On success, the two services returned by that write run the model comparison with their own streams and callbacks. Relating the actual game's random draws, the earlier offer, and its raw port return to the same measured invocation remains a premise. [Joined exchange](../proof/shared-responder-v2/anonymous_responder_link.rs) · [Verification and ordinary compilation](../proof/shared-responder-v2/anonymous-responder-link-evidence.json)

The original CryptoVerif process now supplies the calculation in that comparison. On a common successful epoch, pair the two responder scalar draws and interpret the game's primitives as specified. The checker translates the process's operations on the submitted first flight and its search over earlier publications. For a fresh external response delivered faithfully on that call, five verified lemmas derive the second flight and both directional keys at the final journal entry. Applying this pointwise result to the release still requires a joint law for the native random draws and their failures, an interpretation of arbitrary peer point encodings, and faithful delivery from the game ports. [Original game terms and assumptions](../proof/shared-responder-v2/issued_terms/SCOPE.md) · [Verification receipt](../proof/shared-responder-v2/issued_terms/evidence.json)

Model preparation now uses the same admission decision as the responder dispatcher. On a returned serial call, the constructor runs exactly when the first flight is permitted and its epoch has the approved model. That call appends one addressed responder submission, including when construction fails or the submitted flight is rejected. Once that lane is spent, a retry skips the checkpoint hash and makes no new submission. An interruption during construction can still consume work before the journal records a returned call. The replay covers full and undersized model caches and counts the actual 1,192,099,840-byte hash calls. The integrated check verifies 2,195 bodies across 19 crates, including the five original-game lemmas on the revised source graph. [Admission proof](../proof/shared-responder-v2/selected_admission.rs.in) · [Retry fixture](../proof/shared-responder-v2/selected_preparation_vectors.rs.in) · [Verification receipt](../proof/shared-responder-v2/selected-preparation-evidence.json)

The local replay uses two independent handlers backed by the 1,192,099,840-byte public checkpoint and an ordinary Snow peer. It checks successful inference, model-input rejection before any poll, cancellation on the second poll, and the ordinary writer for an ineligible offer. In the cancellation run the peer decrypts the entire response even though the flush reports failure. The model proof checks 2,166 bodies across 16 crates. The native replay passes 29 suites using 38 locked registry packages. [Native cases](../proof/shared-responder-v2/opaque_selected_vectors.rs.in) · [Replay evidence](../proof/shared-responder-v2/anonymous-application-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_anonymous_application.py --weights .tools/qwen3/weights.bf16 > /tmp/anonymous-application.json
cmp /tmp/anonymous-application.json proof/shared-responder-v2/anonymous-application-evidence.json
python3 -B proof/shared-responder-v2/check_anonymous_responder_link.py --weights .tools/qwen3/weights.bf16 > /tmp/anonymous-responder-link.json
cmp /tmp/anonymous-responder-link.json proof/shared-responder-v2/anonymous-responder-link-evidence.json
python3 -B proof/shared-responder-v2/check_selected_preparation.py --weights .tools/qwen3/weights.bf16 > /tmp/selected-preparation.json
cmp /tmp/selected-preparation.json proof/shared-responder-v2/selected-preparation-evidence.json
```

### Honest application traffic on the retained channel

The V2 continuation consumes the transport produced by that epoch's measured
handshake. The source proof follows both unused Noise directions and the failure
flag through the handoff. On a complete, authenticated canonical request, the
continuation consults the length source exactly once. A permitted response
length within the negotiated cap produces the canonical synthetic response under
that transport's send key, at nonce zero with empty associated data. A refusal
ends the session. The length source receives no request, key or ciphertext.
This covers the outer request record for body lengths down to zero. Inference
has its own minimum envelope and status rules. [Session and release contract](../proof/shared-responder-v2/retained_wire.rs.in)

Both the service and this continuation read the request frame under the fixed
61,466-byte limit before checking the negotiated limit. An attempted response
writes the four-byte header and ciphertext separately, then flushes. A failed
write can expose a prefix, including the full write argument. After a successful
flush, success requires reading a framed 32-byte receipt equal to SHA-256 of
the response ciphertext. The comparison covers returned read, write and flush
calls with their actual transferred bytes and success flags. Fix the same
optional response ciphertext and a host rule that chooses the next reply from
the previous calls and current read, write or flush argument.
The two returned executions issue identical application I/O and stop after the
same call. When they attempt a response, their terminal result also agrees.
This covers a host that selects a different cut after seeing a write argument.
The real service's provenance proof identifies its handler invocation and
encrypted event. The replay compares the expanded executable Rust bodies
used in the provenance and I/O proofs.
[Wire comparison](../proof/shared-responder-v2/wire_io.rs.in) · [Adaptive host theorem](../proof/shared-responder-v2/adaptive_wire.rs.in) · [Service source](../tee/boundary/src/effects.rs)

The application comparison must still realize the issued game’s packet and
setup calls under the real and ideal client, peer and host schedules. The returned-write comparison requires an authorized size choice by the first size-dependent write.
A construction that submits the response to the packet game has an earlier deadline at that submission. An application bound must account for missed choices at the respective deadlines. Private delivery, adversary-owned requests, observations while a
call is blocked, instruction and memory accesses, and deployment timing still
belong to the whole-run comparison. [Response header deadline](../proof/ideal-attestation/header_deadline_mass.md) · [Private delivery](../proof/ideal-attestation/addressed_callback.md)

The shared setup is an explicit platform assumption. Instantiating this target
for a release requires selecting the exact client, verifier, measured service,
bootstrap and policy, establishing port restrictions and continuing key custody,
and justifying the joint timing, failures, entropy and budget accounting for
their deployment. Where the two transition laws differ, use the existing
first-discrepancy bound. The x86 hardware sessions exhibit successful issuance
and inference for one development configuration. They supply no deployment-wide
probability or proof of platform isolation. [Hardware observations](../tee/nitro/README.md#local-client-hardware-test) ·
[Measured-device comparison](../proof/ideal-attestation/coupling.rs)

The remaining application obligations cover compiled execution and cryptography,
correspondence of the actual scheduler and private deliveries to these laws,
interrupted memory custody, and one concrete bound for the same artifacts and
budgets. V2 discharges fresh issuance within the shared-resource model. The
release-level inequality and the original V1 fresh-attestation claim remain open.
[Application completion criteria](APPLICATION-PROOF.md#remaining-proof-obligations)

### Checking the public and private paths together

One staged application now contains both the admission-gated external responder and the honest client's private delivery adapter. Its 23-crate verification includes 3,207 checks. The recorded replay authenticated the predecessor dependencies and verified 191 bodies again against the combined application source, including the joined responder and the original game terms. Ordinary Rust type-checked the executable paths. The two controls rejected preparation on a spent public lane and delivery to the wrong private socket. The joint scheduler, timing of private calls, and release probability bound remain open. [Combined checker](../proof/shared-responder-v2/check_joint_private_admission.py) · [Combined receipt](../proof/shared-responder-v2/joint-private-admission-evidence.json)

With the private retry adapter, the same 23 crates account for 3,219 checks. The replay authenticated 40 compiled dependency files and reverified 193 application bodies, five responder-link proofs and five original-game lemmas. Its private scheduling theorem applies to the chosen calls that return. A whole-run proof must still reproduce the observations and costs while either side waits. [Retry checker](../proof/shared-responder-v2/check_joint_private_retry.py) · [Qualification receipt](../proof/shared-responder-v2/joint-private-retry-evidence.json)

```sh
source scripts/env.sh
python3 -B proof/shared-responder-v2/check_joint_private_admission.py > /tmp/joint-private-admission.json
cmp /tmp/joint-private-admission.json proof/shared-responder-v2/joint-private-admission-evidence.json
```

### Next proof steps

The padded candidate now has one bounded V2 schedule for on-demand launches, partial reads, genuine private deliveries and separate service confirmations. Match each executable’s returned and pending operations to that schedule, including enrollment, socket identity and protected queue creation. Identify the external state and coin functions that yield the deployed and ideal trial laws. For the modeled schedule with shared registration and protected queue, the ideal-side loss is the weight of trials whose first differing addressed read returns unequal answers. For the public reader, only delegated reads can carry that weight. Bound the remaining addressed reads for the selected responder and bound the real-side first discrepancies. [Public reader and weighted residual](../proof/padded-simulator-reader/README.md) · [Worker and phase accounting](../proof/padded-simulator-loss/README.md) [Explicit probability bound](../proof/padded-joint-schedule/BOUND.md) The fixed leakage projection already permits specified timing, access and transfer-count events. Establish when the actual projection supplies them and carry them through the comparison. Fixed frame widths remove the need to predict successful payload lengths for the wire. [Single-history comparison](../proof/padded-joint-schedule/APPLICATION.md) · [Live two-worker replay](../proof/padded-joint-schedule/REPLAY.md) · [Observation boundary](security-experiment.md#exact-observation-boundary)

For the padded single-port simulator, certify the weight of rows where the reached challenge, enrolled socket, matched Noise roles, and returned fragments have the prescribed joint law. The remaining ideal charge is at most the uncertified weight. Account for pending and failed operations across the same original population. The eager simulator now activates receipt processing when the addressed public cursor reaches the end of the complete response, including an exact fill before the next empty probe. For the modeled roster its advantage is bounded by the cryptographic term plus the weights of real-side first discrepancies and differing alternate-arm public reads, each divided by total roster weight. At a reached exact fill, the checked native reader now supplies the private record and the addressed receipt writer. A separate service read may return before the public EOF probe. Its observed bytes determine acceptance, and every returned confirmation consumes the pending entry exactly once. Applying these facts to a release still requires binding the addressed socket, parked record, published frame and activation order. [Native private delivery](../proof/padded-eager-delivery/README.md) · [Service confirmation before EOF](../proof/padded-eager-confirmation/README.md) [Eager simulator and bound](../proof/padded-eager-simulator/README.md) [Restricted port](../proof/padded-simulator-port/README.md) · [Certified row weights](../proof/padded-simulator-port-bound/README.md) · [Selected response reader](../proof/padded-client-response-read/README.md)

For one enrolled socket, the certificate now reaches the first eleven request
bytes after issuance, a complete offer read and both complete Noise flights.
On a certified row, the two executions have identical joint histories through
that read. The environment can stop on any earlier joint observation with the
same ceiling on missed weight. Applying the certificate to a release requires
the weight of rows that satisfy its issuance, key, seal and routing premises.
[Request-prefix certificate](../proof/padded-port-request-certificate/README.md)

Across an enrolled roster, a public reader may choose its next socket, phase,
offset and budget from the preceding commands and replies. For two executions
with the same reader and sampled roster, the first different read observation
must have a pending answer on exactly one side. The absolute difference of
accepting weights for any test of these stopped logs is at most the weight
of pairs with such a first difference. In the joint experiment, a delegated
read publishes the protected port's answer, with a pending reply mapped to
absence. Equal schedule events can still differ in a timing or access observation
or in the private replies. The joint theorem counts the first observable difference
once on each within-arm comparison, including handshake and receipt rounds.
Instantiating the bound requires the actual native observation streams, their
release weights and the packet allowance for the same budget.
[Adaptive socket routing](../proof/padded-session-routing/README.md) ·
[Joint-history reduction](../proof/padded-session-routing/joint.rs)

Application fragment reads can be served from the selected worker’s emitted ciphertext with zero additional shared-responder calls. The split dispatcher proves this for fully published request and response frames after the matching endpoint handoff. The executable registry now carries each enrolled worker’s original second handshake into the continuation and retains its client and service sinks. The physical publication proof accounts for a visible prefix after a failed write and a complete visible frame after a failed flush. When a peer reads before its sender returns, the overlap proof uses the accepted bytes already present in the same-direction relay journal. It reconciles the native count at return without advancing the peer twice. Connecting the kernel to that journal and the enrolled socket remains a physical premise. [Outstanding-send proof](../proof/padded-overlapping-publication/README.md) Twelve local authenticated sockets supplied timed transfer metadata across six interruption cases. The measured syscall counts and times describe those cases; the release still needs its joint scheduling and transfer law. [Split dispatch](../proof/padded-continuation-port/README.md) · [Enrolled registry](../proof/padded-continuation-registry/README.md) · [Partial publication](../proof/padded-physical-publication/README.md) · [Timed transfer evidence](../proof/padded-transfer-observations/README.md)

On one enrolled direction, let `S` and `R` count bytes reported by the sender and peer, and `B` be the attempted size of the outstanding send (zero between calls). The exact feasible acceptance interval in the ordered count model is `[max(S, R), S + B]`. Across enrolled directions, the product of those intervals is exactly the joint feasible set in the count model. All six recorded four-direction histories admit a joint witness. The physical reader can also keep one call outstanding across repeated polls. A wait preserves its cursor, a returned absence advances the phase, and the other worker can continue. A full release comparison must account for what the host learns from the placement of waits and retain the physical socket and framing assumptions. [Accepted-byte interval](../proof/padded-transfer-frontier/README.md) · [Outstanding reads and native replay](../proof/padded-outstanding-read/README.md)

The bounded-retry roster proof counts every complete tape, including unused suffixes and tapes for workers after the first exhaustion. Under independent uniform draws, each accepted weighted row has the same copy factor. The executable selector scans the two byte tapes independently. For jointly uniform cells, causal interleaving of returns from different workers preserves the full tape law and every stopped-history vote. The byte layout gives an exact bijection to the heterogeneous word tapes, including zero-width and unused attempts, with the original retry denominator. [Byte-layout proof](../proof/padded-retry-byte-layout/README.md) Applying these counts to the release requires the joint law of the entropy provider, its failures and the scheduler under the same public conditioning. [Independent retry law](../proof/padded-rank-joint-law/README.md) · [Executed selector](../proof/padded-retry-selector/README.md) · [Interleaved entropy theorem](../proof/padded-interleaved-entropy/README.md)

The normalized application bound accepts a separate primitive-advantage ceiling for each worker. In the interleaved packet tester, with M other workers and F scheduler decisions, operand selection and its final replay perform at most min(4M, 2F) local traffic seals. Handshake setup has a separate cost for each stage reached. It requires pricing the induced tests on positive-weight tickets and counts a worker’s cost only on the success portion of the complete retry population. The registry read proof also identifies a zero simulated-read discrepancy for rosters whose reached operations all have matching addressed observations. To apply these bounds, supply the release’s tester budgets and show which observed actions meet the read coverage condition, including waits, failures and interruptions. [Tester primitive counts](../proof/padded-interleaved-primitive-work/README.md) · [Normalized application theorem](../proof/padded-roster-advantage/README.md) · [Reached registry reads](../proof/padded-registry-reads/README.md)

A host can now choose each next registry read from the replies it has already received. On a ready interval the registered seat supplies the same public answer and successor as the eager generator. Enrollment, publication and outstanding physical reads still require their own transitions. With mixed registrations, a separate comparison charges primitive advantages to honest workers and accounts for corrupt callbacks, queries and replays in the tester budget. The final test can inspect corrupt retained state. The bounded-retry proof now uses one stopped test that sees physical waits, corrupt outputs and the environment’s private replies. The host chooses its actions from public history and the environment’s public signal. Each trial is charged at its first timing, returned-byte, other public or private difference. Failure tapes keep their original weight. A physical completion supplies the registry’s result when its ticket, endpoint, epoch and observed frame range match. Applying the bound still requires the external joint laws and the honest and corrupt recipient registrations. [Full stopped test](../proof/padded-wait-experiment/README.md) · [Mixed application bound](../proof/padded-mixed-wait-application/README.md) · [Physical return](../proof/padded-terminal-registry-read/README.md) [Online registry reader](../proof/padded-online-registry-reads/README.md) · [Mixed roster and tester cost](../proof/padded-mixed-roster/README.md)

Across an arbitrary finite roster of independently sampled honest workers, the packet scheduler can choose the next send after observing earlier actions. An honest client can choose its private input at a reached cut while another request is outstanding. The joined application carries the addressed handler result through the private return queue and can satisfy a read from the actual emitted frame. Corrupt callbacks use the channel retained for their designated ID. The application launch step receives a stopped handshake as a unit. A separate packet proof lets the host read part of A’s first flight, inspect a fragment from B and use it to decide whether to resume A. Joining that cursor to private application events and accounting for sibling activity that changes the issuer’s output or stopping point remain open. [Interleaved application](../proof/padded-interleaved-application/README.md) · [Per-worker packet reduction](../proof/padded-interleaved-roster/README.md) · [Interleaved flight reads](../proof/padded-interleaved-flight-cursors/README.md) · [Native private submission](../proof/padded-delayed-honest-request/README.md) · [Registered corrupt channel](../proof/padded-corrupt-run-registration/README.md)

The fixed-sender comparison candidate accepts the private input at the reached cut and queues the authorized handler's actual result. Its wire continuation receives only the socket and direction when a send is due. It emits a stock fixed-size plaintext using the enrolled transport. For the modeled population this removes the ideal-history discrepancy from the bound. The remaining terms price the honest cryptographic tests, the first differing real-side histories and the disagreements after exhaustion. A weighted choice of the whole setup can mix unequal conditional tape counts while preserving the original weight of stopped and censored setups. The full V2 theorem also requires one simulator per adversary that works across environments. A private admission decision or an internal worker phase can determine whether the candidate emits a frame before the observer has received a corresponding public event. Establish the available observation at each such decision, or charge the difference for a policy using only prior authorized observations. [Fixed sender and stopped bound](../proof/padded-online-ideal-publication/README.md)

At a request-ready socket with a matching read permit and a one-byte phase-three probe, the padded application distinguishes two equal-length private envelopes. A one-token envelope returns a byte and a zero-token envelope returns an absent result. For two equally weighted paired runs with this behavior throughout, a single simulator with identical prior authorized information has acceptance error at least one half in one environment. The general bound subtracts the weight of earlier distinguishable views and uses both actual acceptance rates on the complete populations. A release assessment needs those views and the probabilities of reaching these cuts. [One-byte request presence test](../proof/padded-request-presence-test/README.md)

For the padded x86 candidate both endpoints now have a native execution witness. Two independently launched measured enclaves completed the same public two-token workload with the reproducibly built x86 client. For that ELF the instruction check covers the admission predicate on all length and token operands, the encoded header, the prompt-copy operands and the encoded slice supplied to the TCP request routine. Refusal at the checked prompt, UTF-8 or encoder guard bypasses that call. These observations establish two completed histories for the selected binary pair. The release-wide stopped laws, client code beyond the checked instructions, and operator selection require further evidence. [x86 artifact pair and signed launches](../proof/padded-x86-nitro/README.md#native-x86-client-and-service)

On the native x86 client the TCP routine takes the caller’s encoded slice through the request-capacity guard, zero-padded record construction and one-shot seal. At a successful return the public ciphertext length equals the established request capacity plus 29. For ordinary successful writes both native Linux syscall paths offer exactly the remaining header or ciphertext suffix. For returning errors the initialized Rust error decoder retries that suffix only on EINTR. The cancellation-aware glibc path can instead enter pthread unwinding before the syscall or after an interrupted return. At both cuts the checked unwind tables specify no language-specific cleanup handler across the eight frames through main. Given an empty thread cleanup list, the forced-unwind stop callback writes only to its stack before it returns to the unwinder or enters longjmp. Its decision depends on the end-of-stack flag and the unsigned comparison of adjusted frame and saved stack addresses. When the callback targets the intact startup frame with its original guard, the current cleanup list is empty and the thread-specific-data-used flag is clear, the initial thread resumes at its saved startup continuation. It reaches libc exit with status zero if it was the last thread and the Linux thread-exit instruction with status zero if other threads remain. The probability of reaching either cut, the runtime cleanup state and the eventual disposition of the request buffers remain open. Both original native sessions contain the predicted frame at their signed offer capacity. Two additional signed launches recorded the issuing client instruction for both parts of the request. In each launch the direct syscall returned four bytes for the header and 16,421 for the ciphertext on the sampled TCP descriptor. [Native client dispatch observations](../proof/padded-x86-nitro/native-write-dispatch-evidence.json) These results constrain the bytes and count at a reached write. They leave the joint probability and timing of reaching it open. [Native request sealing and write operands](../proof/padded-x86-nitro/native_request_seal.py) · [Observed frame sizes](../proof/padded-x86-nitro/native-request-seal.json)

For the pinned x86 client on the cached AVX2 path, the service's Poly1305 proofs now apply to the client's constructor, padded authentication input, block processing and finalization. Given the one-time key and valid slices, the native comparison receives the computed tag for the response ciphertext with empty associated data. The result assumes ordinary relocated calls and conforming memory routines. The one-time key's relation to the session key and the primitive security bound remain separate. [Native Poly1305 evidence](../proof/padded-x86-nitro/native-poly1305-evidence.json)

After completed request writes, the x86 client issues response reads on the same stream descriptor. A successful kernel return fills the outstanding suffix by its returned count. An exact fill of the response capacity plus 34 bytes reaches the frame check. A matching big-endian prefix, fresh receive slot and healthy channel are required to pass the ciphertext and plaintext destination to authenticated open. Both original hardware archives match this frame width. This supplies the native call and its byte ranges for the response comparison under the allocation, copy and ordinary-return premises. With the pinned Snow ChaChaPoly methods, the final tag comparison accepts exactly equal 16-byte tags. The adapter resets the cipher object’s key on either ordinary return. Authentication failure marks the channel failed and clears the plaintext workspace. An exact successful count reaches the response unpacker. The native unpacker checks the record header and zero padding. After a complete receipt write, the client places a separate copy of the accepted record and its status in the caller’s result slot. A zero receipt-body write instead clears the record destination and reaches failure. The verified cleanup epilogue preserves the result slot and restores the caller’s saved registers and stack. After that return, the native caller wipes the encoded request and passes only a completed response’s body to its duplicated stdout descriptor. For one signed hardware session the client’s stdout duplicate delivered the complete fixture body to the observed collector pipe. [Fixture delivery](../proof/padded-x86-nitro/native-stdout-evidence.json) A verified collector maps each enrolled pipe to a private seat, buffers short reads and delivers the body once after EOF and qualified success. The linked cancellation path can also reach libc `exit(0)`. Equal bytes, EOF and exit status cannot distinguish a complete return from a premature zero exit with that prefix. In a second signed fixture run the client-side tracer observed the caller’s success-specific stream close. The checked collector can use that event together with exit status and EOF. Deployment must bind that observation to the authorized private client. [Native completion witness](../proof/padded-x86-nitro/native-completion-evidence.json) [Collector proof](../proof/padded-x86-nitro/private_pipe.rs) Authorizing that recipient for private deployment, connecting the primitive computations to the cryptographic game and instantiating the joint event law remain open. [Caller output proof](../proof/padded-x86-nitro/native-client-output.json) [Native response handoff](../proof/padded-x86-nitro/native-request-seal.json)

On the retained padded client, successful UTF-8 validation and the compiled token and length checks precede the application request. In separate fresh non-debug launches, the same token setting and five input bytes produced a request for `hello` and an immediate request-phase EOF for a malformed UTF-8 input. With `hello` and a zero token setting, the client instead reached the encoder rejection and the observer again received EOF. These are client invocation and refusal witnesses. The earlier-view distribution determining the simulator's presence-test term remains open. [Native admission checks and signed runs](../proof/padded-x86-nitro/README.md#when-the-authenticated-client-sends-its-first-request)

For the first request-byte probe, an exclusive TCP receiver can make a causal prediction from two ordered observations: peer write-half closure and the subsequent unread byte count. In the checked FIFO model the fallback prediction can differ only on a trial where an inconclusive sample subsequently yields data or EOF. The stopped-history bound counts those trials once, and two non-debug launches exercised the pending, data and EOF cases. Applying the bound to the ideal arm requires a source for the same timely resource observations and their joint deployment law. [Classifier, theorem and captures](../proof/padded-x86-nitro/README.md#predicting-the-first-request-byte-from-tcp-readiness)

The first-byte predictor now composes with the packet and issuer comparison for adaptive observers. Within each weighted trial the observer can choose its next socket or stop based on its actual earlier results. Real and ideal trials are counted separately. If their predictor-history distributions match the corresponding model marginals, the added bound is the sum of the two fractions of trials first reaching an unqualified probe or a race. Neither fraction has been established for deployment. [Adaptive comparison and archive cuts](../proof/padded-x86-nitro/README.md#adaptive-request-probes-in-the-application-bound)

An alternative for qualified one-byte request probes uses the syscall entry and exit events. At entry it retains the socket route under the issuing task. A stop can occur while that call is outstanding, including after another task returns. At exit the retained route and numeric return class determine the addressed result at the first public header octet. The comparison preserves the public history and outstanding calls at every bounded cut. Applying it requires the deployed projection to supply the enrolled route at entry, the task and class at exit, and the intervening events at their actual times. The native two-socket replay exercises all three return classes with one blocked task. [Pending probe proof and replay](../proof/padded-x86-nitro/README.md#reconstructing-a-completed-one-byte-request-probe)

For an interrupted request peek the observer must also preserve the interval between the kernel restart marker and signal return. A per-task stack retains the socket route through that interval. The stopped-history comparison covers ordinary handler calls, nested suspensions, and fresh entries after restart. Two x86_64 TCP traces exercise signal return with EINTR and automatic restart, respectively. Using this comparison requires the projection to provide the qualified restart and signal-return events in order, including events while the handler runs. [Signal proof and native evidence](../proof/padded-x86-nitro/README.md#interrupted-and-restarted-one-byte-peeks)

One public dispatcher now covers changing honest and corrupt participant rosters on every reserved retry tape. It selects each move from the preceding public transcript. The bound integrates the worker prices on successful tapes, the weight of successful executions whose first public decision diverges, and the actual difference in final votes on exhausted tapes. It retains the original participant and setup weights, including censored outcomes. Instantiating those terms for a deployment requires its physical event correspondence, conditional laws and tester costs. [First differing public decision](../proof/padded-dynamic-emission/README.md) · [Complete population theorem](../proof/padded-dynamic-dispatch-population/README.md)

For this dynamic driver, the packet operand chosen before the first reply and the response chosen after any first reply both obey the packet game's admissibility rules. Under the stated handshake hypotheses, the complete-ticket condition reduces to the numerical price of the resulting primitive tests. The verified local meter supplies the bounds for traffic seals and the measured handshake stages. Deployment-specific cryptographic ceilings and the cost of external callbacks still enter the final inequality. [Dynamic tester theorem and meter](../proof/padded-interleaved-primitive-work/README.md)

When the bounded selector exhausts its attempts, the executable failure constructor starts the registered actors with clean state. It uses only the reached coordinates and consumed attempt counts. Changing unread entropy preserves both stopped votes. The failure charge is zero if both experiments stop before the first application round. Other post-failure behavior needs the release’s actual law. [Causal retry exhaustion](../proof/padded-causal-exhaustion/README.md)

At the request handler and at private response delivery, the issued-channel proofs attribute the accepted record to the intended earlier publication, another matching sender, or an authentication failure by that cut. On a completed zero-ID response, the original packet step can publish the native handler’s flushed frame and park its encoded record for that recipient. Extending either attribution to a complete-run probability requires counting other senders, uncaptured events and later matching sends that affect the complete-run test. [Native response publication](../proof/padded-real-response-publication/README.md) · [Active request attribution](../proof/padded-active-request-origin/README.md) · [Active response attribution](../proof/padded-active-response-origin/README.md)

The receipt-origin proof now binds the privately delivered bytes to the exact parked record and the addressed digest frame to the raw receive return for the same saved publication. Its premises include that publication and the private completion. [Receipt-origin proof](../proof/response-token-budget/guarded_receipt_origin.rs) · [Verification evidence](../proof/response-token-budget/receipt-origin-evidence.json)

The guarded delivery driver now follows one eligible authenticated invocation through response publication, a completed receipt writer and a single private delivery. In a local Qwen replay an independent peer decrypted `Hello!`. The fixture checked the driver’s 36-byte framed receipt against that ciphertext and confirmed the driver refused duplicate completion. General schedules, stops and their probabilities remain open. [Guarded-driver verification](../proof/response-token-budget/guarded-delivery-evidence.json) · [Local replay](../proof/response-token-budget/guarded_delivery_local-evidence.json)

For the fresh two-token test, instantiate the finite batch with the release’s source inputs and weights, or justify a reduction to that finite law. Include rejected offers, handshake failures, unreturned operations and silent responder calls in its denominator. Bind the executable source stages and the candidate’s fresh final draw to the same public test in the release experiment, including the observations available during preparation. The checked comparison ceiling of 578/65,536 gives a gap for this candidate once the source acceptance probability is bounded. An alternative sizing rule may give different probabilities. [Fresh public test](../proof/response-token-budget/fresh_publication.rs) · [Stock comparison](../proof/response-token-budget/stock_range.rs)

The archived [V3 length experiment](security-experiment-v3-length-archived.md) admits a once-only, addressed response-record length before submission. V2 still requires an authorized signal from its own history by that deadline. [Current responder authority](#shared-setup-and-allowed-operations) · [Addressed submission gate](../proof/causal-ideal-submission/submission.rs) · [Scheduled length disclosure](../proof/ideal-attestation/scheduled_ideal_release.md)

On the request side, the original V2 source and comparison sessions now submit the stock CLI input and return the first four bytes on the addressed request writer. With equal authenticated caps, the same fixed comparison prediction cannot pass both of two distinct tested prompt lengths. V3’s later response disclosure does not supply this earlier request input. [Request-side deadline and scope](../proof/v2-request-submission/README.md)

For the equally weighted 32- and 34-byte ciphertext-header test, an ideal policy with success probability q gives a test of its own precommit view with distinguishing gap at least 2q−1. This identifies the earlier-view probability bound needed to turn the two controlled completions into a V2 limitation for all such policies. No deployment bound on that view is established. [Decision-view proof and assumptions](../proof/v2-response-deadline/README.md)

For the response-size limitation, the combined policy supplies a candidate for the registered one-token handoff. Establish which worker observations the deployed simulator actually receives before each submission. Fix its fallback table once per adversary and bound its errors across every admitted environment, including ordinary successful responses. For the stock candidate, first bound the source probability of returning the header announcing 32 ciphertext bytes on the same addressed read, including refusals. Use the raw responder exchange at the current call to identify the published source headers. For the word-free source proof, establish how the concrete setup fixes the private draws and failures of each reached transition, and obtain the corresponding setup weights. If that probability exceeds the permitted gap plus 2/65,536, the current stock candidate cannot meet the target for that environment. A revised candidate would need a decision available before publication, followed by a fresh check across all admitted environments. For unrestricted stock requests, the interval rule covers all token ceilings. At each reached submission, identify the actual environment command and host action, establish readiness on its addressed socket, and carry the session, response journal and unused coins through the next call. The mixed dispatcher covers response and receipt transfers and their acknowledgments. Connect the deployed entropy source and its failures to the finite fair-tape model, populate the reached transitions for each arm, and account for actions handed to the enclosing scheduler. Bound the error on full headers and on bytes or timing exposed between the sampled response rows. Then connect the real service, ideal functionality and both fixed game arms to their full execution distributions, preserving each environment's choices, empty returns, addressed private deliveries and termination. Bound the first difference at each still-matched history and carry those costs, together with the cryptographic term, through the issued application theorem. The fair-bit constructor supplies the four distributions once the actual samplers are established. A per-socket histogram supplies only one input at one decision. [Issued application bound and its four distribution premises](../proof/shared-responder-v2/stopped_response_issued.rs)

The selected revised ARM64 client now has direct checks of its challenge and ephemeral-key RNG paths, including relocated dispatch targets and OS read-loop behavior. This establishes where a successful client draw comes from. The selected client’s public-key method also has executable checks on 77 inputs, including every raw clamp alias for one scalar. Universal native arithmetic correspondence and the joint law of returned bytes, failures and scheduler choices remain open. [Revised public-key handoff](../proof/v2-client-public-key/README.md) [Revised client entropy qualification](../proof/v2-client-entropy/README.md)

1. **Connect the cryptographic game to the implementation.** Bind each reached native private draw
   to the corresponding game activation under the actual joint entropy and failure laws. The
   packet proof already counts the 32 raw seeds for each clamped exponent, and the service fill
   proof covers fixed return schedules. Connect the byte-level history test to the selected
   projector’s decoding, field operations and output encoding. The existing RFC 7748 and cofactor
   proofs cover noncanonical inputs, twist points and zero. Instantiate the security assumptions
   for the selected hash, DH and AEAD operations. Cover failures and prior first-flight
   publications under the same history. The returned external comparison already ties an issued
   offer and responder reply to the two service workers and their selected model. Carry that
   correspondence through the actual game ports on both fixed bits. Count attempts, direct
   primitive queries, computation time and both guessing orientations.
   [Original responder terms](../proof/shared-responder-v2/issued_terms/SCOPE.md) ·
   [Exponent law](../proof/noise-packets/packet_exponent_law.md) ·
   [Service entropy fills](../proof/entropy-sampling/README.md) ·
   [Selected projection](../proof/public-key-sampling/PROVIDER-LADDER.md) ·
   [Issued model and returned service](#running-the-issued-public-model-for-an-unregistered-peer)
2. **Prove what each party can do at each scheduled event.** Bind the protected connection,
   registration, chosen peer and first-flight classification to the same live session. The roster,
   ticket and returned worker carry the needed local authority. Show when they become available on
   both schedules. The original registered finish now checks its actual port return against
   the selected digest. The V2 journal supplies the counter-zero receive and raw receipt.
   Both modeled histories now identify the call that spends the receive counter. Establish
   that they cover the game's actual submissions, including any external users of that table,
   and show when each arm receives its ciphertext. Each receipt driver can now choose its writer
   from its own public history and poll a separate private recipient under a general
   admissible receipt policy. Its finite stopped-trial bound now separates the first public
   or private difference from missing returns. The selected TCP receipt projection now covers
   the local success return and constrains peer bytes under same-stream custody. Calibrate those
   first-difference masses from system returns under each allowed policy
   and cover the actual timing, ownership and bytes at pending calls. Bind the deployed connection to its modeled socket
   and grant. The [revised ARM64 client’s request handoff](../proof/v2-arm64/README.md#request-on-the-authenticated-client-connection) carries its own socket and sending key to its request seal. A development observer captured the 47-byte ciphertext on that client connection. For the full real exchange, connect the worker’s actual receive, open, handler and response to that same request.
   Cover reachable observer choices, including stops before authentication or receipt installation. Extend the same
   chronological comparison beyond the [attributed initial response window](#charging-a-response-deadline-in-the-full-v2-game) to the request writer, later response bytes, stream reads and cancellation
   polls. Account for model preparation before an outcome is known and for
   stops while waiting, including private calls and partially completed writes. The proof must
   reproduce what the environment sees up to each stop, or charge its first observable difference.
   [Concurrent sessions](#routing-overlapping-sessions-in-one-run) ·
   [Protected roster](#selecting-the-worker-from-the-protected-enrollment-roster) ·
   [Issuer and receipt](#from-the-registered-issuer-callback-to-the-service-receipt) ·
   [Installed receipt and active order](#from-the-submitted-order-to-the-installed-receipt) ·
   [Four-call qualification](../proof/noise-packets/real_record_oracle.md) ·
   [Same-run withdrawal](../proof/shared-responder-v2/run_port.rs.in)
3. **Finish honest response sizing and private delivery.** Establish what the fixed leakage policy has already delivered when the simulator must submit the response to the packet game. The current request-header rule declines on the selected client’s ordinary input range. The split operation now retains the private result until the addressed submission. Bind the deployed worker and its observed callback to that result and establish when the fixed public projection delivers the cancellation outcome. For successful stock-format prompts, establish a permitted pre-submission witness in both experiments or bound the probability of an uncovered choice under each actual stopped schedule. The selected renderer knows the exact count before sealing, but its caller receives that count privately. The existing scheduled ideal release exposes the length only when the fourth header byte is accepted. Neither return by itself supplies a public decision at submission. Use the returned-response and private-poll histories to bound the differences visible at that stop. A later network writer can use a completed, attributed service copy if its full store footprint is available by that write. For the selected CLI, connect the independently scheduled private returns to the same
   public history and release probability law, including a stop during a private read. For the general V2 interface,
   also bind an ID chosen at submission. Cover the two receipt orders, unfinished submissions,
   failed client flushes and a pending service receipt. Bound unavailable, late or different private returns on the same run
   as the header decision.
   [Decision at response submission](#choosing-the-size-at-the-response-submission) ·
   [Decision after the handler returns](#choosing-after-the-handler-returns-and-before-the-game-call) ·
   [Calibrating returned response prefixes](#what-a-public-response-size-profile-can-predict) ·
   [Header and callback bound](../proof/ideal-attestation/joint_header_callback_bound.md) ·
   [Selected text rendering](../proof/model-decoder/TEXT-DECODE.md) ·
   [Ideal release at the header](../proof/ideal-attestation/scheduled_ideal_release.md) ·
   [Conditional response length](../proof/response-seal-footprint/README.md) ·
   [Private account at the client receipt](#delivering-the-honest-return-to-the-existing-private-account) ·
   [Registered submission](#invoking-the-registered-handler-on-the-request-that-arrived)
4. **Evaluate the release claim.** Bind those laws to one approved client, service, model,
   platform configuration and adversary budget. Verify native behavior at the selected observation
   boundary, including timing, access patterns, interrupted key and buffer custody, and costs. Use
   the same artifact tuple and budgets to evaluate the cryptographic term and both experiment
   discrepancy terms. Production qualification needs the operator’s release and observer
   identities, a trusted host for the selected profile, and a witnessed run against that release.
   [Application proof obligations](APPLICATION-PROOF.md#remaining-proof-obligations) ·
   [Release procedure](../tee/RELEASE.md#production-build-and-package)

## Replay

The current padded proof replay shares one fresh strict boundary and roster
build across the simulator, prompt notice, retained disclosure bridge and
Noise extraction checks. Use Python 3.11 with the cryptography dependency
available to the archived fixture loaders. Each article also has a standalone
checker. [Shared replay command](../proof/check-padded-v2-frontier.py)

```sh
source scripts/env.sh
python3.11 -B proof/check-padded-v2-frontier.py
```

The typed whole-session, explicit pending and weighted pending checks share
one strict Verus graph. Supply the same authenticated boundary and roster
exports as for the individual checks. The shared replay reruns each article's
focused negative controls. [Typed frontier replay](../proof/check-padded-v2-typed-frontier.py)

```sh
python3.11 -B proof/check-padded-v2-typed-frontier.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The native suite shares one strict graph across the licensed physical
invocation, repeated probes, weighted adapter, and timing-aware session.
It uses the same authenticated exports and includes the focused negative
controls from those articles.

```sh
python3.11 -B proof/check-padded-v2-typed-frontier.py BOUNDARY_EXPORTS ROSTER_EXPORTS --suite native
```

Run from the repository root with the matching Rust and Verus tools. The
socket checkers also need Python with the standard-library `tomllib` module.
Their local Linux replay used Python 3.13.5. The
issued-game checker also uses the repository’s pinned CryptoVerif 2.13 build
and its generated Noise library. Pass the checker `--work NEW_DIRECTORY` to
retain the generated games and full proof transcripts. [Tool setup](../proof/noise/README.md)

```bash
source scripts/env.sh
python3 -B proof/shared-responder-v2/check.py
python3 -B proof/shared-responder-v2/check_interleaved.py
python3 -B proof/shared-responder-v2/check_retained_wire.py
python3 -B proof/shared-responder-v2/check_issued_game.py
python3 -B proof/shared-responder-v2/check_issued_keys.py
python3 -B proof/shared-responder-v2/check_issued_bound.py
python3 -B proof/shared-responder-v2/check_wire_origin_game.py
python3 -B proof/shared-responder-v2/check_wire_origin.py
python3 -B proof/shared-responder-v2/check_issued_external.py
python3 -B proof/shared-responder-v2/check_issued_model.py --weights .tools/qwen3/weights.bf16
python3 -B proof/shared-responder-v2/check_run_custody.py --weights .tools/qwen3/weights.bf16
python3 -B proof/shared-responder-v2/check_approved_first.py --weights .tools/qwen3/weights.bf16
python3 -B proof/shared-responder-v2/check_client_stream.py --weights .tools/qwen3/weights.bf16
python3 -B proof/shared-responder-v2/check_owned_application.py --weights .tools/qwen3/weights.bf16
python3 -B proof/shared-responder-v2/check_application_reads.py --weights .tools/qwen3/weights.bf16
```

The replay checks the public forwarder and adaptive cut theorem with Verus
`--no-cheating`. Its negative controls remove a dispatch charge, a public
observation, and a protected successor. It also verifies the exact measured
service prefix in the staged boundary, compares it to the service on partial
and failed I/O, and checks that Rust rejects epoch reuse and transport
extraction. The software fixtures exercise control flow with a test provider.
[Replay checker](../proof/shared-responder-v2/check.py)

The recorded replay passed 724 service-prefix comparisons and 36 pending-I/O
schedules with 24,408 paired observations. The reported verification counts
include imported obligations and overlap between invocations. [Replay result](../proof/shared-responder-v2/evidence.json)

The interleaved replay verifies the current service source with the measured
prefix, the packet driver, and the combined application article. It links the
verified router into six paired software schedules comparing the service and
candidate on both fixed packet bits. Each schedule starts two blocked workers.
The packet response selects which worker resumes. The cuts cover stopping,
read failure and two completed handshakes with ten routed submissions between
them. The replay compares 2,486 service observations and 71 scheduler
observations, including silent submissions and refused retries. Verification
controls exercise the protected-state charge, private connection and application deliveries, packet-game
cost, observer setup, full ideal marginal, metering, routing and word consumption. [Checker](../proof/shared-responder-v2/check_interleaved.py) · [Replay result](../proof/shared-responder-v2/interleaved-evidence.json)

The retained-channel replay compiles the original service separately from the
staged service and continuation. A peer using public deterministic coins, a
binding marker and the selected Noise implementation runs 75 schedules against
each path. The 824 completed calls agree on requested sizes, bytes and return
flags. The peer independently decrypts every flushed response. The schedules
include a failure at each of the 17 calls in a successful session, along with
boundary lengths and invalid receipts. Three additional cases check that a
refused or excessive length and a noncanonical identifier suppress the
synthetic response. [Checker](../proof/shared-responder-v2/check_retained_wire.py) · [Replay result](../proof/shared-responder-v2/retained-wire-evidence.json)
