# Conditional application theorem for an isolated V3 epoch

**Claim.** For one authenticated address, one admitted prompt of at most 64
bytes, and the pinned two-token Qwen application, the real and ideal
experiments below have identical distributions of stopped application
histories. Every finite adaptive distinguishing test has advantage **0**
under the following architecture and channel assumptions. This is a
relaxation of the current Linux deployment. In particular it places the
notification queue, local receipt and private worker behind a trusted
interface. The original deployed experiment continues to have upper bound 1.

## Notification-receipt time profile

This weaker profile is the working target for the deployment proof.
The existing stronger application theorem and its timing obligations
remain recorded below. The one new permitted release is the receiver's
exact `CLOCK_MONOTONIC` sample in nanoseconds immediately after receiving
the matching readiness datagram in the current epoch. It is distinct
from the local response-record receipt used to qualify the readiness
bit. The event carries the timestamp for either bit value. A stop before
that event contains no receipt timestamp; no timeout supplies a substitute.
The known absence of a receipt *so far* follows from the online event
stream. Pending syscalls, poll returns, their exact timing and other
observations before receipt still require a causal explanation.
[Receiver clock sample](checkpoint_observer.py)

### Epoch supervisor ownership

For each authenticated address and epoch, assume the trusted supervisor
holds exclusive authority over the notification endpoints, the publication
timer and the addressed writer from enrollment through teardown. Its enrolled
dispatcher and receiver exercise the endpoint rights specified below. Only
its designated publisher may arm, change or cancel the publication timer.
Only its designated writer may write to or close the writer end for that
address. Teardown ends these rights before the resources can serve another
epoch. Applying this assumption to Linux requires accounting for inherited,
duplicated or transferred descriptors and for tasks sharing those rights.

The host may still schedule, interrupt, probe or stop as the experiment
permits. The recipient may read a prefix or close its end. The simulator
must account for observed timer requests and returns, wakes, contention,
partial I/O, failures and their timing at the actual stop. The ownership
assumption grants the simulator no additional disclosure. The channel
theorem and replay option below concern notification origin only. Timer
and writer ownership are deployment premises.

Both capture arms run real Linux processes. Before forwarding, the trusted
supervisor checks the role in the client environment against the role it
selected. If the adversary can read `--canonical-candidate-role` or
`V3_TRUSTED_CLIENT_ROLE` before the first notification, testing for
`genuine` has probability 1 in the genuine capture and 0 in the cover
capture. A role-tagged file obtained after termination establishes which
arm ran. An earlier distinguishing test requires access at the earlier
stop. Both captures use the same public enclave name.
[Capture launcher](session.py) · [Role enrollment](canonical_candidate_profile.py)

In the real–ideal theorem the simulator can supply the real client's fixed
public label without learning the prompt or receiving an extra disclosure.
It must also reproduce the joint law of observable query results, errors,
timing and subsequent interactions at each stop. If an independent interface
gives the adversary an authentic world label that must differ between the
real and ideal experiments, the same test has probability gap 1 there.
Applying the theorem therefore requires identifying who can read each field
and when. Endpoint ownership alone leaves those access rights open.
[Host and simulator interfaces](../ideal-attestation/joint_environment.rs) ·
[Receipt-time simulator](receipt_time_profile.rs)

### Exclusive notification channel

The working ownership contract covers one authenticated address and one
epoch, from enrollment through teardown. The channel starts empty. Only
the enrolled dispatcher may insert its single notification carrying the
latched readiness bit. Only the enrolled receiver may remove it. Teardown
ends the epoch and prevents later operations from changing it. The next
epoch starts with a fresh empty channel.

For every finite prefix of the active epoch, the sequence of packets already removed followed
by the packets still queued is either empty or exactly that dispatcher's
notification. Consequently a successful receive has a unique source
even when the host stops at that read. The quantified prefix represents
the channel's possible actions mathematically. A deployment satisfying
the contract can apply the theorem without collecting a log of them.
The argument allows a blocked send, an empty read, sender termination
and a receiver failure after
unlink. The simulator obtains the existing receipt timestamp only at the
qualified receive cut. A stop between unlink and that disclosure is a
separate prefix. Ownership adds no disclosure and imposes no delivery or
timeliness guarantee.
[Epoch transitions, prefix invariant and successful receive](receipt_time_profile.rs)

The stopped application bound accepts this ownership contract directly
as its receipt evidence. Packet tracing and the later empty-queue check
are optional evidence for the Linux experiments. The ownership proof
needs neither. Matching the public dispatch opportunity, receive timing,
loss or failure, and earlier or later observations remains necessary,
as does faithful online delivery of the authorized timestamp. The Linux
observer's sender checks and a successful capture establish properties
of particular receives. A deployment claiming exclusive ownership must
enforce isolation of both endpoints across the entire epoch, including
other tasks in the enrolled process, descriptor transfer and teardown.
Run `replay_session.py VERIFIER SESSION --assume-exclusive-notification-channel`
to report the receipt origin conditional on this contract. Replay labels
ownership as assumed and rejects recorded evidence of additional queue
insertions. Paired replay accepts the same flag on `compare_cover_transport.py`
and reports the conditional origin separately for each epoch alongside the
existing receipt-time disclosures. A missing receipt has no attributed origin.
The unconditional Linux upper bound remains 1.

### Which endpoint needs exclusivity for receipt origin?

Only the sender needs exclusivity to attribute a successful read by the
enrolled receiver. The queue must still start empty and accept at most
the dispatcher's one notification. The proof now allows any reader to
remove a queued packet. If another reader acts before enqueue, the
enrolled receiver can still get the notification. If another reader
consumes it first, the enrolled receiver misses it, even when that
other reader subsequently fails to copy the byte.

For a qualifying receipt the proof constructs the existing stopped
application theorem's receipt witness. Every competing removal stays
in its original position in the queue history. The selected read still
requires the enrolled receiver's identity. The host's other observations,
including the competing reader's result, and the timing and probability
of a missed receipt still need to be matched. This relaxation makes no
additional disclosure. The pathname-bound Linux fixture checks the
sender of an individual packet and still needs deployment evidence
for the single-sender condition.
[Queue refinement and competing-reader cuts](receipt_time_profile.rs)

### Credential checks on a shared notification queue

The stopped application proof also accepts evidence about just the packet
at the enrolled read. This route allows other senders, other readers and
preexisting queue entries. Compare the profile's credential-checked receipt
timestamp with the timestamp for a genuine dispatcher packet at the same
read and clock sample. Before the target, or after a timestamp has already
been disclosed, both produce no new timestamp. At any other selected read
the two timestamps differ in exactly these cases:

- A genuine dispatcher packet fails the enrolled PID or pidfd identity
  check, or its byte disagrees with the latch.
- A foreign packet passes both identity checks and carries exactly the
  one-byte encoding of the latched bit.

Thus, at a particular cut, ruling out those cases suffices for the timestamp
field. In particular, another task in the enrolled process can pass both
identity checks. With its opposite-bit packet the generic Linux observer can set
`public_received` before `result(expected)` detects the wrong bit. The
profile's qualified timestamp is absent in that case. That earlier wake,
other raw observations, missed delivery,
other public and private fields, and correspondence of the read and its
time across experiments remain obligations of the application proof.
The packet's source tag is evidence for the auditor only. A Linux PID and
pidfd match alone cannot supply that tag for same-process traffic.
[Exact mismatch criterion and application receipt evidence](receipt_time_profile.rs)

The addressed cover receiver already holds the cutoff decision from its
one-shot local ticket exchange. It now checks the received byte against
that latch before storing the public message or setting `public_received`.
A missing latch or opposite bit terminates the read without that wake.
Either matching bit can wake the caller. Private delivery on a positive
bit still waits for successful client exit. The timestamp remains the
sample taken immediately after the receive. The wake can occur later,
after credential validation, acquiring the latch lock and scheduling.

The first-publication theorem equates this byte check with the receipt-time
profile's qualification rule for every packet and latch value, conditional
on reaching publication. The previous receiver allowed a stop between storing the message and signaling
the event. Linux tests exercise both matching bits, both mismatches and
both bytes with no latch. This covers the addressed cover receiver only.
The genuine receiver lacks an independent local copy of the decision.
Raw dequeue, failure, internal worker wakeups and exact wake timing still
require deployment evidence. A same-process sender carrying the matching
bit can still pass.
[Cover receiver](addressed_reference.py) · [First-publication proof](receipt_time_profile.rs) · [Linux receipt tests](test_dispatch_receipt.py)

For the previous receiver with a separate `public_received` flag, agreement at every stop
through a finite horizon can now be checked at up to four positions. Use
each arm's first message store and first event signal, if reached, and
compare the corresponding field in the other arm at that position. The
stored value includes the byte and its exact receipt sample. The theorem
uses each receiver's own packet, credentials, target and progress. A
rejected packet or a store beyond the horizon can leave these fields
identical even when the two raw reads differ.

The positions must describe a common observer order fine enough to stop
between the two operations. Equal clock readings alone cannot establish
that order. A Linux regression test on that implementation observed the stored byte
while the flag was still clear.
That test established a reachable intermediate state. It supplies no
bound on its duration or frequency. The theorem covers these two fields;
raw syscall timing, waiter scheduling and all other observations remain
part of the application comparison.
[Finite stop criterion](receipt_time_profile.rs) · [Linux stop test](test_dispatch_receipt.py) (earlier revision `315c3655`)

The current genuine and addressed cover receivers publish one immutable
message under a condition lock. A message read, a readiness query and a
wait all use that same stored value. Zero is a valid readiness byte.
At each completed query the flag equals the presence of the message.
Separate queries can straddle publication. Through any finite horizon,
checking each arm at the other arm's reached publication position is
necessary and sufficient for agreement of these two state fields at
all positions. There are at most two such comparisons per pair.

This proof uses the publication positions on a common observer timeline.
The Python runtime and condition lock must implement the specified
synchronization. A raw memory observer or a host timing a blocked lock
acquisition, notification, scheduling or waiter return has additional
observations to match. The stored clock sample still comes from receipt.
The full-queue diagnostic records its drained packet separately.
[Receiver implementation](checkpoint_observer.py) · [Two-position theorem](receipt_time_profile.rs)

For a given stop, inclusive brackets around each successful publication
can replace exact onset times. Compare the earliest genuine onset with
the latest cover onset, then the latest genuine onset with the earliest
cover onset. Agreement in both comparisons is necessary and sufficient
for agreement for every independent choice of onsets inside the two
brackets. The stored payload includes the receipt sample. If the two
actual onsets have a known dependence, that evidence can narrow the set
of possible choices. Clock-tick comparisons here concern state through
the end of a tick; ordering stops within a tick needs finer evidence.
[Bracket theorem](receipt_time_profile.rs)

A local Linux diagnostic exercised eight pairs of credential-checked
receives with the readiness byte zero. It sampled the monotonic clock
immediately before and after the real publication call. Across these runs
the genuine publication fell between 32,634 and 75,148 ns after its own
receipt sample. The cover range was 33,722 to 41,990 ns. At 50,000 ns
after each arm's own sample, the first genuine publication was still
pending while its paired cover publication had happened. The other
seven pairs had both published. This compares presence at a relative
delay; the archived messages retain their distinct absolute samples.
The instrumented local sender and preset cover latch exercise the
receiver paths only. The measurements establish neither a latency limit
nor a difference in population probability for the deployed Qwen epoch.
[Measurement program](measure_receipt_publication.py) · [Clock samples](receipt-publication-local.json)

Across all fixed receipt-relative delays, the largest absolute difference
in the two archived publication fractions is **at least 1/8 and could be
as large as 8/8**. Both limits are sharp given only the brackets. At
40,793 ns the possible counts already force a difference of at least one.
A single assignment of onset times inside all sixteen intervals achieves
a maximum difference of exactly one across every delay. At 37,157 ns,
a different assignment permits all eight cover publications and zero
genuine publications. Ordering within each arm suffices for this analysis;
reordering the trial pairs leaves the bounds intact.

Run `python3 measure_receipt_publication.py --analyze receipt-publication-local.json`
in this directory to reproduce the counts and the assignment. At each
threshold the proof bounds each arm's count by the number of latest and
earliest onsets at or before the threshold. Those bounds can change only
at an interval endpoint. These are empirical presence tests at a single
delay chosen for all trials. They do not estimate a population advantage
or cover adaptive stops, payloads and the rest of the host history.
[Count theorem](receipt_time_profile.rs) · [Replay and witness construction](measure_receipt_publication.py)

A full session can now collect the same bracket with
`session.py launch --measure-publication` on a measured dispatcher.
Replay with `--require-publication-bracket` requires a successful
credentialed receive, matching enrollment and sender pidfd inode evidence,
and an ordered pair of monotonic samples after receipt. The samples
enclose the publication call and are archived for offline analysis.
The simulator still receives only the authorized receipt timestamp.
On the positive cover path, replay also checks that the upper sample
precedes or coincides with the receiver's observation of client success.

In a non-debug Nitro session with the bounded prompt `Привет!`, the
genuine client returned `Прив` and the receiver published bit one between
381,572 and 395,981 ns after its receipt sample. Replay verified the
signed offer, policy, captured response receipt, and prearmed dispatcher.
The clock evidence comes from the instrumented observer. The attestation
authenticates the service; it does not sign the observer's clock samples.
[Genuine session replay](dispatcher-genuine-publication-bracket-fixture/replay.json)

An independent non-debug cover session used the same cutoff policy and
bounded private prompt, published bit one, and delivered the same private
answer. Its publication occurred 1,009,735 to 1,037,320 ns after its
own receipt sample. From 395,981 through 1,009,734 ns inclusive after
each receipt, the genuine message was present and the cover message
was still pending. In particular the difference at 500 µs follows for
every completion of the two measured brackets. Replay computed the
window with `compare_cover_transport.py --require-publication-bracket`.
The verified rule also covers overlapping intervals, equal endpoints and
either arm publishing first. The pair refutes exact presence agreement
for these two instrumented runs. It supplies no population frequency
and the host's ability to make or time a query remains part of the
observation model.
[Full paired replay](dispatcher-cover-publication-bracket-fixture/comparison.json)
· [Cover evidence](dispatcher-cover-publication-bracket-fixture/replay.json)
· [Stop-window theorem](receipt_time_profile.rs)

### Receipt-relative publication gate

The optional `--gate-publication` profile exposes a successfully installed
message once the monotonic clock reaches the receipt sample plus 2 ms.
Both receivers apply the same delay to either readiness byte. Queries
read the slot and check the clock under its condition lock. Waiters
recheck the same predicate after notification or a timed wait. An absent
message stays absent, and a late installation becomes visible on the
next query. The addressed cover worker waits for this gate before using
the message for private delivery. The stored timestamp is still the
original receipt sample.

The logical visibility position is the later of installation and the gate.
Consequently, if both installations finish by the gate, message presence
agrees at every receipt-relative stop, however different their earlier
installation times. For late installations the theorem gives the exact
possible and certain disagreement windows from the two brackets. The
payload is retained, including its own authorized timestamp. To replay
the gated profile strictly, pass `--require-publication-gate` and
`--require-publication-bracket` to the replay or comparison command.
[Gate implementation](checkpoint_observer.py) · [Visibility theorem](receipt_time_profile.rs)

The verified probability bound allows both late and missing installations.
For a common test of the entire presence trace, under any finite coupling
of the two trial laws, its acceptance gap is bounded by adding the
probability that installation succeeds on just one side and the two
probabilities of late installation. Missing on both sides contributes zero.
This bound allows arbitrary dependence. Assigning numerical probabilities
requires evidence for the deployment and the host strategy under study.
[Presence-test bound](receipt_time_profile.rs)

The 2 ms setting exceeds both upper bounds in the preceding ungated pair.
It is an engineering choice for the fixture. Admission, receipt timing,
the internal notification, lock contention, timed waits, actual return
times and private work still have to be accounted for wherever the host
can observe them. The theorem describes query values at their observation
positions. It gives no scheduling deadline or worst-case probability
for late installation.

Two fresh non-debug Nitro sessions exercised the gate with the same
bounded private prompt `Привет!`. Both readiness bits were one and both
addressed answers were `Прив`. Measured from each receiver's own receipt
sample, the genuine installation took 190,970 to 203,321 ns and the cover
installation took 578,390 to 589,078 ns. Strict replay placed both logical
visibility transitions at 2,000,000 ns and found no possible presence
difference at any receipt-relative stop for this pair. In particular,
both API messages were still hidden at 500 µs. The measured intervals
bound installation; the 2 ms transition follows from the clock check.
Actual query or waiter return times can be later.
[Paired gated replay](dispatcher-cover-gated-publication-fixture/comparison.json)
· [Genuine capture](dispatcher-genuine-gated-publication-fixture/replay.json)
· [Cover capture](dispatcher-cover-gated-publication-fixture/replay.json)

### Publisher signal after the gate

The first gated implementation notified condition waiters when it
installed the private slot. A blocked reader could wake before the gate,
discover that the message was still hidden and go back to sleep. The
post-gate-signaling version installs the slot without signaling. It checks
its monotonic clock, sleeps outside the lock while the gate is in the
future, and signals waiters once under the lock after the gate. The
reader waits on the visibility predicate with its own original timeout.
A polling reader at the gate can observe an eligible message while the
publisher is still waiting to run. A caller that was already blocked
can return later.

The verified model covers a publisher stopped after installing, after
checking the clock, or before signaling. Before the gate, neither a
published API message nor the publisher-issued signal can be observed.
A signal implies that the stored message is eligible. When both messages
are installed by the gate, comparing the signal positions of the two
runs suffices to check joint presence and signal occurrence through all
stops. A concurrent Linux unit test parks a reader, holds the publisher
before the gate, and checks both sides of the clock boundary before
allowing the publisher to signal. It also checks that the reader returns.

Measured sessions using that version bracketed the `notify_all` call under the lock.
Replay with `--require-publication-signal` checks both samples against
the installation bracket and receipt-relative gate. The timed call
expresses the publisher's notification, even if there are no waiters.
Kernel wakes, lock contention, spurious or timed returns, and the
return of a specific waiter require separate observations.
[Publisher and reader](checkpoint_observer.py) · [Signal theorem](receipt_time_profile.rs)

Two non-debug Nitro sessions returned the same addressed answer, `Прив`,
and installed their messages before the 2 ms gate. Both API messages
were eligible at 2 ms. The genuine publisher's signal call ran between
2,112,464 and 2,120,521 ns after its receipt sample. The cover call ran
between 2,374,143 and 2,380,191 ns after its own sample. Thus at a
receipt-relative stop of 2.25 ms, the genuine publisher had finished
signaling and the cover publisher had yet to start. This is a difference
in these instrumented publisher traces despite identical logical
visibility. It leaves the frequency and host observability of the
difference open.
[Paired signal comparison](dispatcher-cover-postgate-signal-fixture/comparison.json)
· [Genuine replay](dispatcher-genuine-postgate-signal-fixture/replay.json)
· [Cover replay](dispatcher-cover-postgate-signal-fixture/replay.json)

### Caller-timed receipt wait

The current gated receiver uses a 2 ms polling period anchored at each
caller's wait entry. It samples visibility under the condition lock.
If the message is still hidden it sleeps until the next grid point or the
caller's timeout, whichever comes first. A late probe skips elapsed grid
points. A visible message takes precedence over a coincident timeout.
The gated publisher installs the message and waits through the visibility
gate before continuing. It issues no condition signal, so the two
publisher signal times that differed in the previous fixture are no
longer needed for the comparison. A blocked caller may incur up to one
additional polling period in its requested schedule; actual scheduling
delay can be longer.

For each finite sequence of actual probe samples, the proof derives
the complete list of requested sleeps and the first success or timeout,
including a stop before either. Replacing each successful installation
by one at the gate changes the acceptance probability of any test of
that list by at most the probability of a late installation. This
statement is per arm and retains each arm's own samples, deadline and
missing installations. The cross-arm comparison still needs the gap
between the resulting nominal tests and both late-installation bounds.
Lock acquisitions, poll clock samples, the publisher's own timer, sleep
syscalls and actual caller return times remain observable where included
in the host model.

Use `--require-caller-timed-wait` in replay to require this wait profile.
The recorded period identifies the selected observer implementation. Its
meaning depends on running that implementation. It supplies no kernel
census of other wakeups.
[Reader implementation](checkpoint_observer.py) · [Wait trace and mass bound](receipt_time_profile.rs)

A fresh genuine and cover session pair on non-debug Nitro returned the
same private Qwen answer, `Прив`. Strict replay checked the caller-timed
profile and positive readiness bit on both arms. Relative to receipt,
genuine installed at 398,951–409,758 ns and cover at 570,129–577,959 ns,
placing both logical visibility transitions at 2 ms. Separate concurrent
tests exercised a blocked caller resuming on its own timer. The full
captures measure installation and identify the profile; they do not
measure an individual caller's sleep returns.
[Paired caller-timed replay](dispatcher-cover-caller-timed-wait-fixture/comparison.json)
· [Blocked caller tests](test_dispatch_receipt.py)

### Which late installations can change a wait?

For one stopped wait, follow the same sequence of caller clock samples with
visibility starting at the gate. Let `t` be the first probe that would
return ready. If the tape ends or the caller times out first, there is no
such probe. For a successful installation at `a`, the actual and nominal
sequences of sampled times and wait actions differ exactly when `t` exists
and `t < a`. Installation at the probe itself is visible. Both comparisons
preserve a missing installation as missing.

For example, with a gate at 2 ms and installation at 2.4 ms, a first
eligible probe at 2.5 ms yields the same result as installation at the
gate. A probe at 2.1 ms sees a difference. A caller that never starts
has an empty probe sequence and incurs zero error from this projection.

In a coupling of genuine and cover trials, the advantage for any test
of these wait observations is bounded by the probability of the union
of three events. The test gives different answers on the nominal arms,
the genuine caller probes in its installation gap, or the cover caller
probes in its installation gap. Each trial counts once even if several
events occur. Each arm may have its own receipt gate, deadline and
sampled clock sequence. The result retains the distribution of those
samples and covers the wait projection only. Other visible effects,
including lock contention, remain in the application bound.
[Exact difference and coupled mass bound](receipt_time_profile.rs)

### Absolute deadlines at the notification receiver

The publisher now passes the integer receipt timestamp plus the visibility
delay directly to Linux `clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME)`.
It requests that deadline even if installation ran past it. A polling
caller passes its selected grid point or clipped timeout the same way.
Interruption retries preserve the original integer deadline. Preemption
between selecting a target and entering the syscall can change the entry
time while leaving the requested target fixed. A host stop can still
prevent the call, interrupt a retry, or delay its return.

For two callers whose probes still find the message hidden and whose
common timeout is still in the future, the kernel deadline comparison
has an exact test. Compute the next grid point in each arm using its own
wait entry and probe time. The requested deadlines agree exactly when
the grid points agree or the common timeout falls at or before both. This
also covers waits without a timeout by comparing the grid points alone.
For example, a timeout at 4 ms makes next grid points of 4 ms and 5 ms
produce the same requested deadline. The test applies to the syscall
argument even if the host can separately distinguish the probe times.
[Grid and clipping proof](receipt_time_profile.rs)

The previous genuine and cover captures had kernel deadlines 4,137 ns and
3,778 ns later than their respective receipt gates. The relative sleep
conversion introduced that difference. A local Linux trace of the revised
publisher recorded the exact gate on an interrupted call, its successful
retry, and a separate call whose deadline had already passed.

For a completed measured epoch, run `publication_timer.py RUN` to extract
the enrolled notification reader's clock sleep rows from the per-thread
trace. Save its output as `publication-timer.json` alongside the replay
inputs. The `--require-publication-timer` option checks the requested
clock and absolute deadline on every retry through the first successful
completion. In the joined cover profile it also retains later completed
timer targets strictly after the gate and at or before the recorded
client-success sample. This checks the values and order of those requests.
The trace omits userspace call stacks. The check depends on the host's trace and
thread enrollment. The ordinary measured dispatcher harness does not
select the held-forwarding hook that calls the polling wait. Its reader
trace covers the publisher; other host strategies can invoke the caller
path. Clock samples, syscall entry and return, and contention still need
bounds in the application experiment.
[Timer implementation](public_ticks.py) · [Syscall replay](publication_timer.py)

In the fresh genuine and cover Nitro epochs, each publisher requested
the exact 2,000,000 ns receipt-relative deadline and returned from its
first attempt. Both sessions yielded the private Qwen answer `Прив`.
Installation finished by 220,976 ns after receipt in genuine and by
1,243,894 ns in cover. Cover's receiver then requested one more absolute
sleep, with a deadline 1,184,251 ns after the gate, before sending the
addressed record. The cover source waits for child success on that path.
Genuine's enrolled reader had no subsequent clock sleep. The presence of
a second timer distinguishes these two recorded traces even though the
gate offsets agree. Two traces do not bound the population probability
of that event.
[Paired replay and timer requests](dispatcher-cover-absolute-wait-fixture/comparison.json)

### Credentialed sender exit and the stopped application

In the gated receiver, both roles keep the pidfd returned with the
credentialed positive notification, complete the publication gate, poll
that descriptor for `POLLIN` with a 250,000 ms timeout, and close it when
the poll helper returns. Cover also requires successful child exit before
sending the addressed record. Cover binds its child before starting the
ticket exchange that can authorize a positive notification. This removes
the separate wait for enrollment on the positive path. A zero notification
skips the exit poll. The genuine delivery mechanism and the cover writer
still have distinct continuations.
[Common receiver](checkpoint_observer.py) · [Addressed writer](addressed_reference.py)

An ordinary readable return can expose mask 1 (`POLLIN`) or mask 17
(`POLLIN|POLLHUP`). A live Linux ARM64 control observed both on the same
credentialed descriptor, before and after the sender was reaped. The
application accepts either mask. A host that sees the poll return can
test the distinction and stop immediately. For two finite laws,
`exact_mask_cost` computes the extra optimal final-test advantage from
this distinction within groups otherwise identical through stop.
[Stopped poll proof](sender_exit_poll.rs) · [Linux control](check_sender_exit_poll.py)

For a stable process pidfd with the Linux 6.18.62 `pidfd_poll` semantics,
the order between final task detachment and the kernel lookup that decides
a readable poll fixes the mask. Detachment first gives 17. Lookup first
gives 1. The checked interval criterion states which outcomes are compatible
with known event-order brackets. A successful non-consuming wait
(`WNOWAIT`) reports exit while the task can still be attached. Local
controls for exit codes 0 and 7 observed 1 after that wait and 17 after
a consuming wait for the same sender. The criterion requires the
corresponding kernel behavior on the selected deployment. An observation
available only after a host stop can support retrospective replay and
cannot drive a prediction at that stop.
[Order and interval proof](sender_reap_order.rs) · [Consuming and non-consuming wait controls](check_sender_reap_order.py)

There is also a bound for a **single online simulator across adaptive
strategies**. Consider the auxiliary experiment which marks the first
return of either mask and erases just the choice between 1 and 17. It keeps
the reached return, its exact timing, the descriptor, later masks, failures,
other public observations and all addressed replies. Suppose one lawful
simulator achieves advantage at most ε for this auxiliary game. Draw one
independent fair bit per epoch. At the marked return, publish 1 or 17
according to that bit. The resulting full-game advantage is at most
`min(1, ε + Pr[real execution reaches the marked return before stop]/2)`
for each strategy. A uniform claim takes the supremum over allowed inputs
and strategies. Restoring this mask uses one private simulator coin and
the already simulated row.

To see why the proof covers a host that acts on the mask, fix the coin.
The corresponding auxiliary host can reconstruct that mask immediately
and run the original host on the reconstructed public history. The
environment can do the same while retaining its own addressed replies.
On the real tape the histories coincide until the first marked return.
If the guess matches they continue to agree through stop. The opposite
guess differs at that return even when the final answer is identical.
The fair-coin charge is therefore exactly half the reached probability
for this coupling, and bounds the change in any test. The auxiliary-game
gap still includes every correlation with subsequent waits or delivery.
Its deployment value remains open. The unconditional deployment bound is 1.
[Adaptive game, publisher and finite-law proof](sender_exit_simulator.rs)

Verify these two articles with Verus using `--no-cheating --crate-type=lib`.
For a fresh traced dispatcher run, `sender_exit_trace.py RUN` extracts the
enrolled reader's receipt, gate, poll and close rows. Save the output as
`sender-exit-trace.json` in the session archive. Single and paired replay
accept `--require-sender-exit-trace`. The check relies on trace collection
and descriptor custody and retains the two arms' actual poll outcomes.
[Trace extractor](sender_exit_trace.py) · [Replay controls](test_sender_exit_trace.py)

### The addressed record at a stop inside the writer

The joined cover writer can insert its 16-byte datagram before recording
the send return or announcing completion to the recipient. The stopped
delivery proof follows these as separate transitions, after validation of
the positive notification, passage through the gate, a readable sender
wait, and successful child exit. Composed with the mailbox owner's
one-shot cutoff theorem, any record accepted at the socket is the exact
record frozen before the cutoff. When the registered record implements
the enrolled evaluator, the record handed to the decoder has those same
bytes. A negative ticket or failed exit cannot authorize this handoff.

The proof allows a stop after insertion, a writer failure before the send
is recorded, and a reader timeout. Thus equal accepted records alone do
not establish equal private results. At a given cut two decoder handoffs
differ exactly when only one happened, or both happened with different
frozen bytes. No extra disclosure of insertion, handoff progress or the
record is required. Applying this result to later text reads still needs
the decoder contract and the joint law of availability and timing.
[Owner and stopped handoff proof](joined_sender_delivery.rs)

A local control pauses the writer just after a real Unix datagram send.
The trusted test recipient can peek at the queued record while the
application consumer is still waiting for the announcement. On resumption
the consumer reads the record once. Injecting a failure at the same cut
instead leaves the record queued and the consumer returns without passing
it to the decoder. This control isolates the send and consume path by
supplying an already successful sender wait and child status.
[Linux pending-send control](test_joined_sender_delivery.py)

### Single read-set sender exit

The gated dispatcher has a second enrollment, selected with
`session.py launch --gate-publication --sender-exit-read-set` and the
ordinary dispatcher arguments. Both roles pass the credentialed pidfd as
the sole member of the read set to Linux `pselect6`. The array is sized
to the actual fd. On interruption the helper rebuilds the set and requests
the time remaining to its original monotonic deadline. The cover sender
still checks child success before writing the record.
[Wait and deadline handling](sender_exit_readset.py) · [Launch configuration](session.py)

For the ordinary readable return of a valid process pidfd, the Linux
pidfs and read-set filters give the same count of one and the same
singleton fd for both exited and reaped senders. The stopped-game proof
reconstructs this complete result from the occurrence of the readable
return and its fd. The public publisher uses the current row and leaves
the genuine functionality and every addressed reply intact. For any
adaptive host, environment, and finite stop, the added distinguishing
cost of the returned membership is **zero**. Exact times, syscall
arguments, remaining intervals, retries, failures, whether readiness
ever occurs, and any observable kernel-internal effects still enter the
comparison. The proof assumes the selected kernel implements the modeled
pidfs and read-set filters. Ownership alone supplies no timing law.
[Kernel filter and stopped application game](sender_exit_readset.rs)

Local ARM64 Linux controls exercised both receiver roles, a descriptor
above 1023, interruption, and the exited and reaped cases. The profile is
recorded as `pselect6-read-set-v1`. Strict replay with
`--require-sender-exit-read-set` checks each enrolled reader independently,
including the observed return and retries. A zero-bit epoch performs no
sender wait. Fresh paired non-debug x86 Nitro traces for this enrollment
are outstanding. The unconditional deployment bound remains 1.
[Native controls](test_sender_exit_readset.py) · [Trace replay](sender_exit_trace.py)

### Remaining timeout on a completed sender wait

The singleton read set removes the zombie-versus-reaped mask difference.
On the ordinary writable Linux timeout path, the remaining time returned
by `pselect6` is the request less the elapsed time between two kernel
samples, floored at zero. The proof gives the exact arithmetic range
consistent with enclosing clock brackets, including for a final attempt
after interruption. Kernel clock resolution and scheduling may narrow
that range. In the retained ARM64 control the kernel copied back
249,952,470,593 ns of a 250,000,000,000 ns request, which fixes the
internal elapsed time to 47,529,407 ns. The gate and the later child
success sample alone span 48,088,918 ns. This later sample can validate
a capture retrospectively. A simulator still needs a causal law for
visible timing at an earlier stop.
[Clock proof](sender_wait_clock.rs) · [Capture arithmetic](check_sender_wait_clock.py)

### Socket send by the enrolled receiver

Fix the strategy, including its stopping rule. Let g be the probability
that the genuine recipient has received a qualifying answer by the stop,
and c the probability that the host has observed a socket send by the
enrolled receiver in the socket-based joined cover. The genuine receiver
returns after its wait. The cover has to send the frozen record before its
addressed consumer can answer. When the public view identifies that sender,
the test “answered without a receiver send” therefore has gap g. The exact
optimal advantage on the two bits (receiver sent, recipient answered) is
max(g,c). The two arms can share only the outcome in which neither event
has happened. No extra disclosure to the simulator is used. The proof
also gives the error term when sender attribution is imperfect.
[Stopped joint game](receiver_write_game.rs) · [Cover delivery order](joined_sender_delivery.rs)

A native Linux control followed the enrolled receiver through thread exit.
With a positive ticket and successful child exit it observed a successful
16-byte send in cover and zero sends in genuine. A zero ticket and a
positive ticket followed by child failure produced zero sends in both
roles. These six source-path controls use a latched fixture. The rates g
and c require a deployment law, and the bound concerns this particular
socket-based cover. [Receiver syscall control](check_receiver_write_observation.py)

### Direct handoff after sender exit

In the gated `--direct-joined-handoff` profile, the enrolled cover receiver
stores the already frozen 16-byte record in the supervisor’s private slot
after the qualified positive notification, publication gate, readable
pidfd and successful child exit. The receiver then wakes the single
addressed consumer. Taking the slot clears it. A stop between publication
and wake can therefore leave a record pending. Child failure, a negative
notification, or a stop before publication delivers no record on that path.
The ordinary addressed decoder continues to determine text, empty success,
or rejection. The source uses the existing trusted supervisor and the
existing disclosure rule.
[Single-consumption proof](joined_slot_handoff.rs) · [Addressed handoff](addressed_reference.py)

The launcher commits one child PID and pidfs identity per credentialed
epoch. For cover, it also checks that the enrolled child's actual stdin
is the intended AF_UNIX stream endpoint before publishing that identity.
A failed check leaves the receiver unauthorized. In the genuine direct
profile, the same child handle stays live through its final receiver
join. Retiring the request publisher revokes its borrowed grant fd
before a later epoch can reuse the descriptor number. These source and
native controls check parts of the supervisor's ownership contract.
[Child and grant tests](test_dispatch_epoch_authority.py) · [Ticket endpoint tests](test_cover_ticket_enrollment.py)


For the two observations above, both roles can now answer without a
socket send by the enrolled receiver. If their probabilities of a
qualifying answer by the chosen stop are g and c, their exact advantage
on these two bits is |g−c|. This removes the socket cover’s lower bound
of g when the answer rates agree. Other threads’ writes, the wake of the
consumer, decoder execution, read prefixes and exact times remain in
the full experiment. [Stopped two-bit proof](joined_slot_handoff.rs)

Both direct-profile receivers retain the enrolled child handle and collect
its exit status after a readable positive wait. A zero receipt skips the
status collection. The receiver can get an already reaped status from
the process handle, so identical calls do not establish identical kernel
activity or timing. The ARM64 direct-slot control used the pinned model,
produced `Прив` and reached EOF. The enrolled cover receiver made zero
traced output attempts through thread exit across `sendto`, `sendmsg`,
`sendmmsg`, `write` and `writev`. Strict paired replay uses
`--require-direct-joined-handoff` and checks both enrolled receivers.
[Native capture](arm64-joined-slot-fixture/control.json) · [Trace validation](direct_joined_trace.py) · [Paired status control](check_receiver_write_observation.py)

For the checked model, the slot theorem now follows the winning private
registration through the actual sealed reader. Provided the registered
record came from the authenticated bounded worker and the kernel reads
were faithful, a successful take contains exactly the Qwen result for
the admitted input of at most 64 bytes. At decoder return the result is
the specified text, including a successful empty string or rejection.
Cancellation yields no successful text. Disagreement with the selected
model requires distinct image bytes with the same enrolled digest. A
decoder still in progress can have visible pipe effects before its final
return. [Checked slot decoder](checked_slot_decoder.rs)

At every modeled stop, the bytes already read from the addressed stream
form a prefix of the checked Qwen text. A decoder can publish a prefix
and then fail. Those bytes stay in the recipient's history. The proof
preserves counts, poll replies, EOF, short reads, errors and the original
order of public metadata. Private intermediate operations that produce
no public observation or addressed reply add no history row. Successful
empty output and rejection give the same pipe replies when the probes,
writer closure and metadata agree. Applying this result to Linux
requires matching each modeled publication, closure and read to the
enrolled pipe. [Checked incremental reads](checked_slot_reads.rs)

For the single enrolled recipient, the proof can replace each successful
read's payload with its length while retaining its address, reply kind
and position among the observed events. The private functionality
reconstructs the bytes from the corresponding slice of the selected
Qwen answer. At every prefix the reconstructed history gives the same
next action, stopping decision and final test result, except on paths
where the checked images differ despite equal digests. The reconstruction
uses only the delivered prefix of the answer. The host continues to see
only its original metadata. Other private channels would require their
own retained components. This removes the need to match byte values
independently once the reduced joint law is established.
[Private reconstruction and finite-law bound](checked_slot_reconstruction.rs)

For a comparison across arms, pair any fraction of the original trial
weights, respecting both marginal distributions. On each pair compare
the observer’s retained private state, the reduced stopped history and
the private answer prefix consumed by the stop. The state can include
the original prompt, strategy and random tape used by the observer.
When all three agree, a common test of the state and the original
addressed history gives the same result. Its absolute acceptance gap
is at most the unpaired mass plus the paired mass that differs on any
of the three. For example, a uniformly random private bit and a reply
can each have the same marginal law in both arms. If the reply copies
the bit in one arm and flips it in the other, an observer who remembers
the bit distinguishes with advantage one. Pairing is an analysis of
trials generated by a single legal simulator. The simulator receives
no case label or random tape from this analysis. [Cross-arm coupling](checked_slot_coupling.rs)

The offline auditor takes pairs of independently verified, completed
counted-read sessions, their private case labels and their evaluated
bodies. At public offsets from epoch start it reports empirical total
variation and the disagreement rate of the supplied pairing. Only
receipt and read-side samples enter this projection. For the single
historical counted-wait pair both scores are zero at start and one at
190 and 211 seconds. One selected pair supplies no population or
worst-case guarantee. The auditor emits aggregate scores and runs
outside the public simulation. [Audit format](audit_stopped_reads.py) · [Historical check](test_audit_stopped_reads.py)

A fixed test of the stopped history asks whether the recipient saw a
positive queued-byte count or a nonempty read before the qualified
receipt. It ignores observations at the receipt tick. For the direct-slot
cover, Verus derives that a positive observation requires published bytes,
a successful slot take and a preceding qualified positive receipt. When
the public trace marks that receipt at its actual cut, the test therefore
rejects at every stop. Its acceptance probability in the genuine arm is
a lower bound on the advantage against this cover. Empty counts, pending
polls and EOF do not qualify. The test inspects the recipient’s own
observations and uses no new disclosure.

Four matched historical fixture pairs had zero hits in both arms at
0, 190, 211 and 220 seconds after epoch start. Their empirical joint
total variation on the full recorded receipt and read projection was
respectively 0, 1, 1 and 1. The gap on those fixtures comes from other
observations in the projection. The fixture counts give no bound on how
often early output occurs under another scheduling strategy.
[Stopped-prefix proof](checked_slot_reads.rs) · [Fixed empirical test](audit_stopped_reads.py)

### Gate the genuine staged writer on receipt

In the original genuine profile the dispatcher completes its one-byte send
before returning the frozen record. The staged writer waits until at least
500 ms after the cutoff. The credentialed receiver runs independently:
even with exclusive endpoint ownership, its qualifying clock sample can
occur later than the staged write. An absolute delay from cutoff alone
therefore leaves the pre-receipt test open.

Select `--gate-publication --receipt-gated-output` on the dispatcher
session to select the shared staged writer wait. Once the source is
buffered and the public staging time arrives, the writer in each arm
waits for its receiver’s installed message to become visible
at the receipt sample plus 2 ms. Both empty and nonempty sources enter
the wait. A nonempty write requires bit one. Either bit can release an
empty source. Failure, timeout or cancellation can close the writer.
The direct-slot cover also waits for the publication gate and the sender’s
successful exit before making its record available to the decoder. The
common final wait can therefore start at different times in the two arms.

For either arm, the test for positive queued bytes or a nonempty read
strictly before the visibility deadline now has advantage zero in the
modeled profile. The genuine proof allows an unsuccessful write and a
stop between the kernel’s publication and the writer’s return. The cover
proof uses the actual gate return and all the earlier slot transitions.
EOF, wait calls, clock samples, failures and timing after the gate remain
observable. These still need a joint simulation. [Proof of the two gates](staged_receipt_gate.rs) · [Writer and replay checks](staged_dispatch.py)

Single and paired replay accept `--require-common-receipt-wait`. Replay
checks each writer’s receipt against its independently validated
checkpoint. The cover also requires a direct handoff and a post-gate
slot take for nonempty output. Paired replay rejects a shared writer
paired with an older enrollment. The earlier genuine-only marker retains
its original meaning under `--require-receipt-gated-output`. The offline counted-read audit groups
trials by their configured publication delay. The existing signed
archives contain no matched pair with both counted reads and a nonzero
publication delay. [Session replay](replay_session.py) · [Paired replay](compare_cover_transport.py) · [Counted observations](audit_stopped_reads.py)

The final pipe has two writer descriptors. The stage publishes and closes
one; the retirement worker holds a duplicate until one second after
cutoff, unless teardown releases it first. On a monotonic prefix before
the installed receipt and both publication time conditions permit release,
no bytes have been written. A count returns zero. An ordinary poll on the
empty pipe reports hangup exactly when both descriptors have closed. An
ordinary nonblocking read with positive effective capacity then returns
EOF. Pending calls, errors and zero-capacity reads retain their own
outcomes.

Final closure in that prefix requires an exceptional stage close and
release of the guard. Before the guard’s retirement target, both the
stage and the guard must have closed exceptionally. Thus a failure in one
worker alone need not be visible to the recipient. For two coupled runs,
replay the adaptive reader up to its stop or the first open gate. While
both gates are shut, runs with the same retained private state, metadata
and probe replies give the same adaptive history and test result. A gate reached before the stop still needs a
continuation bound. Applying the ownership premise to this design requires
accounting for both descriptors and their teardown within the supervisor’s
designated writer. Timing records alone cannot establish that custody.
A native control induced stage failure on both roles before receipt.
While the guard was live, the count stayed zero, poll returned no
readiness and a nonblocking read returned EAGAIN. After guard retirement
or teardown, the same empty pipe reported hangup and EOF. The control
uses an oversized fixture source to exercise cleanup. It supplies no
failure probability for the bounded Qwen producer.
[Guard and stage proof](staged_receipt_gate.rs) · [Retirement worker](writer_retirement.py) · [Native failure control](test_staged_dispatch.py)

After publication, the two arms can have different final bodies, write
times, guard releases and callback results. The proof now follows the
reader from the same byte cursor up to the first *observed* difference or
the reader’s stop. Counts compare the available lengths. Poll compares
readability and hangup. A byte read compares only the slice actually
returned. Pending calls, error codes, metadata and either arm exhausting
its horizon also enter the comparison. For any partial pairing of the
original trial laws, the test gap is at most the unpaired mass plus
the paired mass whose retained private state or stopped observations
differ. A post-gate trial can earn full credit even if its unread suffix
or an unobserved write time differs. These rows are indexed by the
reader’s probe opportunities. Applying the bound to the whole application
requires retaining all intervening observable host events and stops in
the joint execution law. [Arbitrary-stop reader and finite-law bound](staged_receipt_gate.rs)

The direct-source proof binds the final pipe’s bytes to the enrolled
decoder. At EOF the bounded staging buffer equals the source bytes
actually written before closure. An upstream failure can leave a proper
prefix of the evaluated answer. A stage failure can also leave a prefix
already accepted by the destination pipe. Both prefixes retain their
byte-for-byte evaluator provenance. A short return fails the stage,
and a stop before the observed return can occur after kernel acceptance.
Completed-capture replay checks the stricter full-write contract. The
failure proof permits every accepted prefix without assigning a deployment
probability to short writes. [Staging proof](staged_source.rs) · [Source EOF control](test_staged_read_returns.py) · [Short-return control](test_staged_dispatch.py)

The staged FIFO also composes with the joint experiment’s adaptive host
and recipient. Between private probes the host can act on its public
history, including relay returns. The environment retains its private
history and may stop before its first read. Only the addressed owner
receives the FIFO reply. The proof preserves the order of other private
deliveries around that reply. For finite laws the distinguishing gap is at
most one minus the coupled mass on which the public rows, private
deliveries and sampled observations agree through the stop. Applying the
bound requires a coupling for the actual deployment.
[Adaptive joint proof](staged_joint_view.rs)

A sufficient local certificate uses one causal receipt-time simulator,
initialized the same way for every protected input. For each allowed next
operation at two related states, a coupling must match the public row,
the other private deliveries and the addressed probe’s observed shape and
consumed bytes. Its matched successors must again satisfy the relation.
If each step loses at most ε of its probability mass, every allowed adaptive
test through d steps has distinguishing advantage at most
`1 − (1 − ε)^d`. The private stage may keep the prompt and evaluator result.
The public publisher sees only its authorized inputs. A deployment proof
still needs the transition laws and a verified ε for them.
The same simulator also admits a bound that can survive arbitrarily many
polls. Assign a remaining advantage budget to each pair of matched states.
For each allowed operation, the unmatched probability mass plus the
mass-weighted budgets of matched successors must fit within the current
budget. A fully matched wait can preserve its entire budget. If the only
uncertain gate loses at most ε mass and every matched successor has zero
remaining risk, the initial ε bounds every finite adaptive stopping
horizon, including a stop before the gate. Other observable failures or
timing differences must be charged wherever they can still occur. The
budget is proof data and adds no public release. No deployment value of ε
has been certified. [Local transition and remaining-budget proofs](staged_joint_kernel.rs)

For a test that accepts only when the environment stops, acceptance by
depth d increases monotonically with d. A path that runs forever contributes
zero to this event. When each arm’s eventual acceptance probability is the
least upper bound of its finite-depth probabilities, the same initial
budget bounds their difference. The two arms may approach their limits
at different rates. This extension needs neither a fixed maximum stop
time nor an expected stopping-time estimate.
[Stopped acceptance](read_risk.rs) · [Eventual receipt bound](staged_joint_kernel.rs)

There is also a necessary condition for using the same simulator across
protected inputs. Apply one host-only test to two genuine inputs, keeping
the public setup fixed. Let Δ be the absolute gap in its two genuine
acceptance probabilities. Couple the two ideal executions, and let ρ be
the mass for which matching the reached public signals, stop decisions,
simulator coins and authorized releases cannot be certified. Then a common
real-versus-ideal advantage bound ε must satisfy `Δ ≤ 2ε + ρ`. This applies
to adaptive private readers that send the same public signals on the
matched paths. Before the first readiness decision the trusted functionality
releases neither bit nor timestamp. In particular, when all these paths
match through the stop, a genuine cross-input test gap forces advantage at
least Δ/2 on one input. A genuine-versus-cover measurement uses a different
comparison. [Cross-input host theorem](causal_host_test.rs)

The same necessary condition can use more than two genuine inputs. Fix a
classifier that guesses which of `n` private inputs ran using only the
public history at a pre-cut stop. It may abstain. For equally weighted
inputs, let `a` be its mean success probability on the genuine executions.
If all ideal paths can be paired by seed with a common reference input
through that stop, the ideal classifier's mean success is at most `1/n`.
Its single guess at a given seed can be correct for at most one input.
Consequently a bound valid for every input must satisfy `ε ≥ a − 1/n`.
For example, a classifier that always identified one of four equiprobable
inputs would force ε of at least 3/4. Applying this requires genuine
success probabilities for the same classifier, host strategy and public
setup across inputs. The classifier's guess and the matching proof add
no disclosure. [Pre-cut classifier bound](causal_host_test.rs)

Two earlier x86 captures used the same genuine client, policy, image and
210-second cutoff with different protected prompts. The first forwarding
return took 13.085 ms for the 64-byte English input and 13.429 ms for the
Cyrillic input. Both pass the fixed 15 ms test. One capture per prompt
gives no statistical bound on Δ. The current dispatcher archives use
different public cutoffs for these prompts. [Historical comparison](test_relay_response_prefix.py)

In the four matched historical fixtures, none of the projected pairs
had diverged at 180 seconds; by 190 seconds all four first differed
on the recipient channel. The offline audit compares receipt and
recipient observations together at each recorded tick, including ties.
This is an attribution within those recorded projections and their
supplied pairing. Other host observations or pairings could give a
different first difference. With `--include-relay-returns`, the audit also
checks the forwarding observer’s recorded socket direction, requested length,
returned count and sample time on the shared epoch clock. At stops of 10,
15 and 20 milliseconds, joint empirical TV on the same four pairs is 0,
1/4 and 1 respectively. By 20 milliseconds the first difference in each
pair is public. The receipt-and-recipient projection alone has TV 0 at
all three stops. These four observed pairs give no deployment probability
bound. With `--include-relay-entries`, the pre-call sample discloses the
leg, operation and demand. At 14.521392 ms one genuine writer-retirement
trial has already entered its receive call. No trial has returned from
that first call yet. Including entries yields empirical TV 1/4 at that
stop, versus 0 for returns alone. [Protected audit](audit_stopped_reads.py)

Two native ARM64 cover controls ran the sealed Qwen producer with the
shared final wait. The positive control delivered eight bytes (`Прив`).
The missed-cutoff control recorded a zero bit, an empty queue, hangup
and EOF. In both, replay bound the stage’s timestamp to the enrolled
receiver’s qualified receipt and checked the two writer-close brackets.
The checks occurred about 400 ms after receipt in these runs. That
interval includes the public cutoff-relative staging target. It gives
no bound on the duration of the receipt wait. [Positive capture](arm64-shared-writer-fixture/control.json) · [Missed cutoff](arm64-shared-writer-miss-fixture/control.json) · [Native replay](check_arm64_direct_checkpoint.py)

With `ZDR_VERUS` set, run `python3.11 check_dispatcher_epochs.py OFFER_VERIFIER`
to authenticate the 25 historical genuine and 34 cover dispatcher epochs.
All 59 signed module IDs match distinct recorded non-debug launches and the
PCRs of the inspected x86 service image. Fifty-seven archives also contain
a matching full image record. The two mailbox peer/shadow archives use the
recorded launch end for the verification clock. The client role is recorded
by the host. The shared writer runs outside the measured service, and zero
of these 59 archives records its receipt gate. The two ARM64 captures above
exercise the cover writer with a local notification stimulus and an archived
receipt. An authenticated x86 run exercising the current gate in each arm
remains outstanding. [Historical dispatcher audit](check_dispatcher_epochs.py)

### One blocking receive on the direct-slot dispatcher

In the direct ARM64 capture the enrolled receiver's Python timeout caused
a readiness syscall before the credentialed receive. It returned while
the simulator was still waiting for permission to receive the matching
notification time. For instance the 65-second poll in the writer-close
capture had 29.901977458 seconds left at return. The new
`--gate-publication --kernel-notification-wait` option enables the
direct slot and configures a blocking datagram socket with a per-attempt
kernel receive timeout equal to the configured epoch duration plus 30
seconds. Both roles still obtain credentials and a pidfd from `recvmsg`.
On a completed single-receive path the preliminary syscall and its
remaining-time field contribute no observation. Setup, pending syscalls,
kernel wakes, deadline expiry, interruption and scheduling remain visible.
A restarted syscall can extend the total wait. The matched receipt
timestamp remains available only after receipt.
[Runtime](checkpoint_observer.py) · [Earlier direct trace](arm64-writer-close-fixture/checkpoint.timer.1227624)

Paired replay with `--require-kernel-notification-wait` checks the enrolled
receiver through exit in both roles. It requires a single successful
credentialed read on the enrolled fd and rejects a preliminary readiness
syscall. An ARM64 run with the pinned Qwen model exercised this path,
returned `Прив` and reached EOF. The local controls cover both readiness
bits, child failure and a kernel timeout with no matching receipt.
[ARM64 capture](arm64-blocking-slot-fixture/control.json) · [Strict replay](direct_joined_trace.py)

A second full-model ARM64 run reached the two-second cutoff with a
positive local receipt ticket while Qwen preparation was still running.
The enrolled receiver received a qualified zero byte. The worker finished
9.621 s after cutoff with the same record as the positive run. No slot
was published and the recipient read only EOF after writer retirement.
The zero notification qualifies for the existing receipt-time release.
A run that times out before receiving any notification has no such
release. Replay with `--expected-bit 0` checks this distinction.
[Negative-path capture](arm64-blocking-slot-miss-fixture/control.json) · [Replay controls](test_arm64_direct_checkpoint_miss.py)

### Bounding final pipe hangup from both writer releases

The staged publisher owns the writing descriptor. The retirement thread
owns the one duplicate. During a completed epoch, the last writer releases
at the later of their two kernel releases. The publisher now brackets its
close call just as the retirement thread brackets its close. For call
intervals [a,b] and [c,d], the arithmetic range for final release is
[max(a,c),max(b,d)]. Intersect it with the reader's last open and first
hangup bounds. Every integer in this intersection has a consistent pair
of release times for these constraints. A missing close or a still-running
thread supplies no finite upper endpoint from that call. This evidence
is retrospective and grants no release to the simulator.
[Release and interval proof](read_private_prefix.rs) · [Capture and replay](staged_dispatch.py)

In a fresh direct-slot ARM64 Qwen run, the publisher released first and
the guard released last. Replay narrowed final hangup from a 133,333 ns
interval to 97,778 ns, between 232,096 and 329,874 ns after the public
retirement target. The recipient read the eight bytes of `Прив` through EOF.
Run `python3 check_arm64_direct_checkpoint.py replay arm64-writer-close-fixture`
to check the capture. This interval constrains the single execution. A
deployment advantage requires the joint law of such events with the
host's observations and the recipient's actions.
[ARM64 evidence](arm64-writer-close-fixture/control.json)

For a completed staging write on the audited ordinary Linux pipe, the
publisher writes at most 1024 bytes into a single buffer and only the
enrolled collector reads it. A successful read takes the smaller of the
current demand and the unread suffix. The collector requests 1, then 3,
then 1024 bytes. There are therefore at most three nonempty returns
before EOF. A native test exercised every buffered length from 0 through
1024. The length here belongs to the bytes actually staged: an upstream
decoder can write a prefix and then fail. Errors, pending calls and
stops before completion remain in the general recipient model.
[Kernel read and write paths](https://github.com/gregkh/linux/blob/v6.18.62/fs/pipe.c#L249-L509) · [Verified cursor](read_private_prefix.rs) · [Exhaustive native control](test_staged_read_returns.py)

### Binding the direct private reference to its checked images

After the public request wake, the gated cover supervisor starts the
addressed decoder from a sealed copy of an enrolled reference executable.
When it also runs the direct producer, that producer executes the same
sealed inode. The supervisor can release its own descriptor while the
producer retains its duplicate. Standby launches use their existing
worker to supply a record and only start the addressed decoder on this
path. The local evidence distinguishes all three checkpoint modes:
`standby-record`, `validated-path`, and `immutable-fd`.
[Reference implementation and replay](addressed_reference.py) · [Executable handoff controls](test_gated_reference_images.py)

Select `--immutable-direct-checkpoint` with the gated direct cover
launcher to bind the weights as well. The supervisor opens the model
once, requires kernel-enforced content seals or an fs-verity measurement
on a supported kernel filesystem, checks the expected size, hashes the
contents using positional reads, and passes that descriptor to the pinned
producer. The producer opens its copy through procfs. The helper hashes
at most 1 MiB per read and needs no second checkpoint-sized copy. Strict
replay uses `--require-immutable-direct-checkpoint` and requires
recomputation with an enrolled reference and immutable model. The
historical direct profile still relies on pathname stability between
validation and loading. Linux descriptor and immutability semantics,
correct hashing, and faithful execution of the enrolled code are
premises of the image argument. Local tests exercised memfd seals and
path replacement. fs-verity received ABI controls on this host.
[Checkpoint handoff](immutable_checkpoint.py) · [Controls](test_immutable_checkpoint.py)

The loader proof allows hashing and decoding to use different partitions
of the immutable file. At every stop each pass has consumed a prefix of
the same image. Once both succeed, the decoder bytes equal the hashed
bytes. If their digest is the selected pin, the full isolated receipt-time
Qwen theorem gives equal stopped application histories, or the two
distinct resident and selected byte strings exhibit a digest collision.
The direct loader control supplies evidence about the bytes used by the
reference. Startup failures, exact hashing and inference times, and
resource effects in the concrete deployment still need their own joint law.
[Immutable-read proof](immutable_checkpoint_handoff.rs) · [Checked Qwen epoch](checked_receipt_epoch.rs)

For direct preparation, the trusted supervisor supplies the admitted
private input to one enrolled process and collects its private stdout.
The proof allows short writes and independently partitioned reads.
Registration requires a successful exit, EOF and a complete conforming
16-byte record. Under the single-stream custody and faithful-execution
premises, only the evaluated record can win registration. The local
ticket freezes it only if registration preceded the cutoff. Late output
cannot change a frozen decision. This derives the private record's origin
for this path without a separate assumption about the winning mailbox
candidate. The sealed producer and opener start with an empty environment.
The dynamic loader, required libraries, CPU arithmetic and the connection
between the supplied private input and its authorized epoch remain
deployment dependencies. [Direct producer proof](direct_preparation.rs) · [Executable and environment checks](test_gated_reference_images.py)

For record integrity, the direct helper and the authorized user may
supply different byte strings if both prepare the token prefix in the
same authenticated request. The verified ordinary generation call then
returns the same evaluator record for both users at the same cancellation
outcome. The helper still needs evidence tying its input to that request.
In a native control the two UTF-8 spellings of “é” (hex `c3a9` and
`65cc81`) produced identical 1052-byte encoded requests and the same
16-byte Qwen record, `56334131000000020000743a00008b2f`. Plain “e”
produced a different encoded request. Equal records settle the
addressed payload question for this case. Input I/O and tokenization
timing remain observable. [Request-binding proof](direct_preparation.rs) · [Reproduce with the enrolled reference and model](check_direct_request_binding.py)

The upstream client proof now starts with an established Noise session.
On successful send it binds the admitted prompt, eight-byte request ID
and session transcript to the exact ciphertext frame accepted by the
client’s I/O interface. It covers protocol rejection and partial writes
on I/O failure. The protected helper can use the resulting request
token to connect the loaded checkpoint to every stopped read of the
enrolled private pipe. Except on a digest collision, those bytes and
the recipient’s decisions agree with the selected model’s evaluated
answer. The link requires the helper’s input to encode that request
and its pipe to belong to that epoch and address. The peer proof now covers what the enrolled server opens when it
consumes the sender’s complete ciphertext frame. It uses the checked
fixed-width reader and the request opener at nonce zero. At the
matching fresh session, transcript and directional key, either the
opened request has exactly the sender’s ID and admitted Qwen body
or that ciphertext fails the cipher’s seal/open correctness condition.
A short read leaves the receive state and output buffer untouched.
A complete refusal clears the destination. Transport delivery before
the stop and deployment timing still require evidence. [Authenticated request and direct helper composition](direct_preparation.rs)

The checked server composition reads the authenticated frame from its peer
stream, admits the opened full-width request to a fresh handler gate,
invokes the V3 Qwen evaluator, encodes its result under the opened request
ID and seals the resulting 26-byte record into a 50-byte frame. The caller
supplies no plaintext request or response between those operations.
Opening the request preserves the server’s reverse key and send slot.
A usable, unused send slot suffices for sealing. If the client reads that
frame, its paired key opens the sealed plaintext correctly, and its receipt
completes, its private candidate is exactly the evaluator’s 16 bytes at the
actual cancellation outcome. An incomplete receipt yields no candidate.
This source-level composition still requires delivery and binding of the
running service to the checked path.
[Response composition](response_preparation.rs) · [Authenticated reader](read_authenticated_body.rs)

The production responder’s own `Ready::process` and `Ready::serve`
contracts have also been specialized to the V3 producer, for both ordinary
and borrowed request buffers. With a 16-byte response capacity, a sealed
reply to a full-width authenticated request contains the 16 bytes from the
reached model invocation and carries the request ID. An admitted request of
the wrong width produces the 10-byte rejection record. The sealed-record
claim also covers a later write or receipt failure.
[Production handler specialization](issued_v3_handler.rs)

The two-stream proof follows the actual framed response write, the client’s
authenticated read and receipt write, and the server’s digest check. If the
client consumes that response and the server reads the receipt bytes written
by that client, server confirmation agrees with private client delivery
when the client transport completes writes by byte count and flush is
infallible. An unfinished or misdirected receipt need not confirm. A short
server write cannot supply a client candidate over a link delivering only
that prefix. Ordinary I/O may report a flush failure after exposing the
whole frame, so the proof preserves the independent client outcome on
that path. The server accepts any correctly framed matching digest. Attributing
it to the enrolled client requires the reverse-stream binding in the theorem.
Both stream bindings still need evidence from the deployed connection. [Two-stream exchange](response_exchange.rs)

The enrolled Noise endpoints now have a source-level key agreement proof.
For accepted endpoints at the same offer and nonce, matching recorded
handshake flights and the Diffie–Hellman agreement law yield reversed
send and receive keys on two fresh channels. The ordinary client’s prompt
preparation and request send then establish the server’s full-width frame
enrollment while preserving the client’s response key. The response proof needs
the primitive seal/open law only for the emitted ciphertext. Establishing
that the receiver actually consumed it remains an I/O condition.
[Handshake and response binding](peer_response_keys.rs)

The opt-in canonical client now connects the in-place reader to that same
request relation. For a valid prompt through 64 bytes, preparation yields
the specified token prefix and zeros every unused slot. Malformed and
overlength reads clear all token slots. The genuine arm can then send;
the cover arm prepares its public prompt and also requires its owner’s
acceptance. For a paired channel, a successful write supplies the exact
encrypted request expected by the enrolled server reader. The application
driver can import the canonical client’s own verified inference crate.
Run `verify_canonical_client.sh --application` from this directory.
[Optimized sender](canonical_client_send.rs) · [Verification driver](verify_canonical_client.sh)

The composed exchange passes the actual one-use client token and stream
from this write to the response exchange. Client delivery and server
confirmation are calculated separately. When the server consumes the
emitted request and the client consumes the corresponding response, the
two primitive open/seal correctness conditions bind the delivered answer
to the genuine evaluator. The private evaluator uses its own input, weights
and cancellation result. Matching these values binds the bytes returned by
a stopped private read to the genuine answer; the slot’s ownership, cutoff
and prefix properties also cover short and unrelated network traffic.
[Canonical exchange and stopped reads](canonical_slot_exchange.rs)

For a selected connection the FIFO proof tracks the actual prefixes
accepted on TCP, read by the relay, accepted on VSOCK and read by the
server. With the queues aligned at the request start, the bytes the server
consumes are exactly the corresponding prefix of the encrypted request.
The join with the genuine evaluator requires the complete frame and
successful authentication. Traffic on another connection and earlier
queued bytes cannot establish this join.
[Request FIFO and fixed-width reader](canonical_request_fifo.rs)

One canonical execution now connects all three FIFO legs. The request reader,
response reader and service receipt reader each consume a prefix of the bytes
emitted on their corresponding route. Fewer than 50 response bytes preclude
client registration. Fewer than 36 receipt bytes preclude service confirmation.
With a complete authentic response, the same execution binds the evaluator
result to the private slot and its stopped reads, subject to the stated input,
weight and cancellation agreement. Attribution of each route and its observation
cut remains a deployment premise. [Three-leg execution proof](canonical_exchange_routes.rs)

For an addressed read, the proof now takes the bytes accepted from the real
decoder and relates them to one step of the receipt-time simulator. When
both reads return bytes, the theorem requires equal read shape and cursor,
and evidence that the ideal queue contains a prefix of the same rendered
model answer. It derives equality of the bytes actually consumed even when
the queued prefixes have different lengths. A zero-width read needs no
agreement about queued bytes. Whole-step agreement still requires matching
adjacent private events and a law for the public observation.
For an entire staged epoch, it suffices to establish once that both queues
hold prefixes of the same rendered answer and start at the same valid byte
cursor. The proof then derives every returned byte and subsequent cursor
through any finite adaptive stop. Each step still needs matching public
observations, private events surrounding the read, and the shape of the
selected operation. An operation addressed elsewhere adds no condition on
the owner's pipe. The real and ideal tapes can use different coin types and
can have different lengths if the environment stops before the extra round.
For finite joint laws, a verified partial coupling that pairs mass
`m` on such histories gives every adaptive test advantage at most `1 − m`.
Each pair may have its own protected answer. The proof counts a pair only
within both original marginal probabilities and with the same private case.
Establishing that mass for the actual deployment remains open.
[Canonical execution and simulator sample](canonical_route_sample.rs)

The offline candidate-owner handoff can run real private preparation after
its credentialed request cue. Add `--model-reference BINARY --weights CHECKPOINT`
to the handoff preflight. It seals and checks the executable and checkpoint,
uses the admitted prompt, and compares the entire computed record with the
archived Cyrillic fixture. The cutoff samples the slot while the computation
runs. Two runs of the same x86 QEMU model helper both received local ticket
1. One missed the cutoff and published 0. The other completed before cutoff,
published 1, and decoded the expected eight UTF-8 bytes from the authorized
slot. A native ARM64 reference control also completed in time and decoded
those bytes. All three runs used the x86 checkpoint probe under emulation
and a fixture transport worker. These elapsed times are
specific to the host and run. [Computed owner control](candidate_model_control.py)

The loopback control replaces the fixture request worker with each complete
staged role function, a fresh software-registry Noise session over TCP, and
the issued service's real response gate. The peer checks the decrypted request,
serves the pinned-model reply computed before the epoch, confirms the receipt,
and independently parses its incoming and outgoing bytes. All eight epochs
returned a 32-byte digest of the observed 46-byte response ciphertext.

| Audit build on the ARM64 host | Public cutoff | Genuine readiness | Cover readiness |
| --- | ---: | ---: | ---: |
| Native ARM64 | 90 s | 0 | 0 |
| Native ARM64 | 210 s | 1 | 1 |
| x86-64 under QEMU | 90 s | 0 | 0 |
| x86-64 under QEMU | 210 s | 0 | 0 |

The native positive genuine client wrote the eight expected UTF-8 bytes.
The positive cover client wrote zero stdout bytes and the owner opened the same
eight bytes from the authorized private slot. Each zero withheld the answer
even though the service eventually confirmed the encrypted exchange. QEMU
missed the long cutoff on this host. These observations use the repository's
test authority and a precomputed service reply. The live cover owner still
computed its own record after its request cue. A claim about x86 Nitro or
about the probability of a miss requires separate evidence.
[Loopback control and checker](check_candidate_loopback.py)

Receipt confirmation also accepts a correctly encrypted failure response.
The original fixture checker allowed such a response to count as a valid
zero. The strengthened checker requires successful validation of the fixture
request and a byte-for-byte match of the full authenticated model reply,
including after a cutoff miss. It reads peer EOF after the receipt. A
deliberately mismatched fixture request produced a credentialed zero and a
confirmed padded failure. The strengthened check rejected it. Native ARM64
fixture reruns with the corrected checks again delivered at 210 seconds and
withheld at 90 seconds in both roles.
[Failure-response control](check_candidate_loopback_mismatch.py)

Four further native ARM64 runs executed the staged service's Qwen producer
on the actual decrypted request over TCP. The peer authenticated its model
copy, established and checked the service floating-point state, ran its
cancellation poll and used the issued-session response gate. All four
authenticated replies matched the independent 16-byte reference records,
and all four peers confirmed the receipts and observed EOF. In this
four-way concurrent run both roles missed at 90 and 210 seconds. A separate
210-second run with only the genuine and cover epochs active delivered in
both roles. The genuine recipient wrote eight bytes to stdout. The cover
recipient wrote zero bytes to stdout and its owner recovered the expected
eight bytes from the private slot. Both authenticated model replies matched
the full reference records and both peers confirmed receipt. These captures
use the software test authority. The probability of a deployment cutoff miss
remains open.
[Native run records](candidate-live-model-evidence.json) · [Live service-model control](candidate_loopback.rs)

### Independent service poll and response selection

Stage the successor with `stage_shared_client.py STAGE GENUINE --verified-canonical-batch --independent-service-poll`.
The final request read establishes one monotonic origin and starts two
absolute waits. The first waiter samples cancellation on the accepted socket
at its first opportunity at or after 180 seconds. The second waits until
181 seconds. Both waits start even if the private model never finishes.
The worker consumes the saved cancellation result. It installs the 16 model
bytes, checks the clock strictly before the response target, and marks the
slot ready with a release store. The selector loads the flag once with
acquire ordering and reads all 16 cells through a mask. A delayed ready
store may lose the race even after a timely clock sample.
[Staged timer and poll](independent_service_poll.rs) · [Protected model slot](supervised_model.rs)

On a miss the selector emits sixteen zero bytes inside the authenticated
channel. A timely model failure still carries the V3A1 tag and the existing
zero count. Both clients check the tag and record shape before registering
receipt at the client cutoff. A miss is therefore ineligible. In both cases
the admitted server path seals one fixed-width response, reads the receipt,
and shuts down the socket before joining the private worker. This changes
availability: a result computed after the service target can no longer
qualify even if it could previously have reached a later client cutoff.
No new public release is needed. Service shutdown after the worker joins
can still reveal the worker's lifetime to an observer of process exit.

The checked gate model erases private worker steps from the public poll and
response-wait history for every finite stop under the same public operating
system opportunities. It proves the cutoff race, separation of the reserved
sentinel from all genuine model records, and the single-seal, 50-byte
response path, including partial writes and failures. A held-worker TCP
control requires peer EOF before releasing the private worker. These
results remove the direct dependency of public wait entry on private model
completion. Actual wake times, shared CPU and cache effects, transport
outcomes, cryptographic assumptions and visible teardown still enter the
full application bound.
[Supervisor theorem](service_supervisor.rs) · [Runtime controls](check_service_supervisor_runtime.py)

The x86-64 service, model and deployment manifest are enrolled in a measured
Nitro EIF. Offline reconstruction verifies the image digest and PCR0–PCR2.
Select `--candidate-profile canonical-supervised-v1` for both roles in
`session.py` and for paired replay in `canonical_candidate_replay.py`.
Replay checks the enrolled client, encoder, policy and service image for
each arm. Fresh hardware-signed sessions for this image remain outstanding.
[Measured image and client identities](independent-service-image-evidence.json) · [Paired replay](canonical_candidate_replay.py)

In the measured service ELF, the path from the successful wait edge through
the handler return executes 65 x86 instructions. With equal object bases,
stack and return address, both outcomes load and store the same 16 lanes.
The block has no conditional branch. Changing lane eight's load to lane
seven's in a copy of the ELF makes the instruction check fail. The check
covers architectural instructions and effective addresses within this block.
[Measured selector check](check_supervised_selector.py)

Both enrolled service binaries implement the source binary32 division, square
root and exponential approximation on the checked scalar paths. The checks
cover every binary32 input encoding under the stated floating-point model.
Division executes 518 instructions, square root executes 898 and exponential
executes 149. For fixed public bases, their checked architectural branch and
address traces are independent of operand values. The checker also follows
the nonempty BF16 RMSNorm path at widths 128 and 1024 through the accumulation,
epsilon load, divider, square root and weight application. Flipping one bit
of the exponential range multiplier in either binary fails the value check.

The initializer in each ELF loads MXCSR `0x1f80` and x87 control word
`0x037f`, then checks both controls on the calling thread. In each worker closure,
every checked path to the compiled generation call takes the success edge of
the captured initialization callback. At the other end of the path, the
session passes the address of the checked initializer to `serve_model`, which
loads it from the corresponding stack argument. The compiled service loads, spills and reloads
this argument on every path to the exchange call, including all five arms
of its protocol jump table.

On the successful scoped-spawn path, the checker follows the exchange
argument through a reference to its live stack cell and a 424-byte copy.
The scope dereferences the cell into byte offset 16 of the worker closure.
The boxing code copies this field into the allocated 88-byte record. The
pthread adapter registers the expected entry, and the matching dispatch
table points to the trampoline that copies the record into the worker's
argument. Changing the capture store to the neighboring field fails the
symbolic value check in both binaries.

These checks establish the field correspondence at the listed sites under
ordinary ABI and library contracts. A whole-path machine proof still needs
to exclude intervening alias writes to the live spill and closure, and to
establish argument preservation across the thread runtime on every path
that reaches generation. [Worker capture checker](check_supervised_capture.py)

The worker keeps its closure pointer in the callee-saved register R14
across channel receive and the request copy. Under the ABI, each returning
receive arm either proceeds to the same copy or takes the disconnected
path, which cannot reach the callback. With the worker's post-prologue
stack pointer as origin, the copy writes bytes `[0x3c, 0x458)` and reads
`[0x459, 0x875)`. The callback occupies `[0x8e0, 0x8e8)` in its caller's
frame. The checker replays the linked libc copy at every destination
alignment. Increasing the copy length until it writes one callback byte
fails the overlap check in both enrolled binaries.

For the service's channel capacity of one, both tags written by a returning
channel constructor are zero, the array-channel variant. All three ordinary
return blocks of the array receiver write a one-byte result tag. Success
also copies 1,052 payload bytes after it, and each error writes a one-byte
reason. These bounds describe writes through the saved output pointer in
those return blocks. The array receiver also has no subsequent direct
stack-relative store overlapping its saved output pointer. Moving an
eight-byte store so that it overlaps four bytes of that pointer fails the
check. Indirect writes during synchronization remain open. [Worker receive checker](check_worker_receive.py)

Across the complete decoded executable sections of each enrolled service, the
only explicit MXCSR load is in this initializer. Thus ordinary execution at
the decoded instruction boundaries preserves the SSE mode after setup,
assuming the kernel preserves thread controls across switches, signals and
system calls and the process executes only enrolled code. Sticky status
flags may change. The separate x87 control word also has four writes in libc
floating-point formatting. Changing the session's initializer address or
replacing its readback with a second MXCSR load fails the respective
machine-code check. [FP control checker](check_supervised_fp.py)

Operand-dependent instruction latency and the joint
host trace also remain open. To replay, run
`python3 check_supervised_arithmetic.py SERVICE Z3 --candidate-profile PROFILE`
from this directory with the enrolled service and its matching profile.
[Arithmetic checker](check_supervised_arithmetic.py) · [BF16 RMSNorm checker](check_supervised_norm.py)

### Worker with a fixed floating-point initializer

The optional specialized worker eliminates the callback-pointer preservation
obligation for initialization. The service passes the Rust function item
through two generic signatures. Its type determines the callee at compile
time and carries no runtime pointer. In the measured x86 service the worker
executes a direct call at `0x52e524` to the checked initializer at
`0x52af50`. Every worker path to the generation call at `0x52e5a4`
takes the successful readback edge. Failure exits evaluation. The checker
rejects redirecting that call to readback alone and inverting its success
test. These results assume ordinary execution of the measured instructions,
ABI-respecting returns and kernel preservation of per-thread controls.

The same ELF passes the scalar division, square root, exponential, BF16
normalization, 16-lane response selection and 300-second retirement checks.
A local socket test forces initialization to fail and verifies that the
producer never runs, the peer receives the scheduled all-zero miss and
receipt handling completes. All eight socket controls passed on native ARM64
and on the x86 musl test binary under QEMU user-mode with the shortened test
clock. The image
measurement and generated client policy cover this separate offline build.
The supported distinguishing bound for joint host observations, including
wakeups and departure, is still 1.
[Machine checker](check_specialized_initializer.py) · [Offline image record](specialized-worker-300-image-evidence.json)

To stage this version, add `--specialize-worker-initializer` to the existing
`--verified-canonical-batch --independent-service-poll --public-lifetime-seconds 300`
options of `stage_shared_client.py`. The recorded service was built at the
source root and with the compiler listed in the image record. Two release
builds at that source root produced identical service bytes. Moving the
source tree changed the ELF hash. From this directory, replay the checks
using these commands.

```sh
python3 check_candidate_policy_client.py CLIENT ENCODER POLICY --candidate-profile specialized-worker-300-v1
python3 check_public_lifetime_machine.py SERVICE --candidate-profile specialized-worker-300-v1
python3 check_specialized_initializer.py SERVICE Z3 --require-measured-service
python3 check_service_supervisor_runtime.py STAGE/tee --specialize-worker-initializer
python3 build_supervised_eif.py SERVICE MODEL BOOTSTRAP EIF_BUILD NEW_OUTPUT --candidate-profile specialized-worker-300-v1
```

The session launcher and paired replay accept the specialized profile and its
pinned external client, encoder and policy. In an offline socket check, the
enrolled x86 client sent a distinct challenge in each role and rejected the
archived offer. A policy with zero PCR0 failed before connecting. The encoder
produced distinct canonical requests for the two control prompts. Use
`--qemu PATH` for the client check on an ARM64 host.
[Client policy check](check_candidate_policy_client.py)

A separate ARM64 software-authority loopback used the specialized worker,
the full BF16 checkpoint and a 210-second cutoff. In one serial pair, both
roles returned the authenticated model-reference record with readiness 1.
The genuine recipient received eight bytes and the cover recipient received
zero. The probe used loopback TCP and a test registry. The pair supplies a
functional check of the specialized worker under the production time budget.
[Recorded pair and client check](specialized-worker-live-model-evidence.json)

With `--observe-enclave-departure`, paired replay reports readiness and
whether a host inventory query had completed and reported the enclave absent
by 300 seconds from host launch. A query spanning the threshold counts at
completion. A capture ending early with the enclave still present leaves the
second bit unknown. Successful replay requires either a reported absence or
coverage through the 330-second watch, so its 300-second projection always
has both bits. These semantics distinguish the recorded observation
from the guest timer and the instant of physical departure.
[Departure replay](enclave_departure.py) · [Paired replay](canonical_candidate_replay.py)

Replay also checks an elapsed-time constraint across the two logs. The host
finishes its initial running-inventory query before starting the capture
subprocess. It joins that process before starting its first departure query.
The recorded session interval must fit between those two host events, even
when the observer and host have different fixed monotonic clock origins.
The signed module ID already matches the launched enclave in the offer replay,
and the departure monitor follows that same launch ID.
[Launch identity check](check_dispatcher_epochs.py) · [Session window check](enclave_departure.py)

For the 210-second checkpoint, publication waits at least another 0.5 seconds.
A completed absence report by 300 seconds therefore requires the initial
running query to have completed by **89.5 seconds after host launch**. Equality
is allowed. This bounds the probability of that recorded event by the
probability of sufficiently early setup for completed captures. It uses the
capture order and equal elapsed-time rates for two clocks on the capture host.
It requires no guest clock or retirement-cause premise. An independent host
observer could query earlier, and a stopped run could end before publication.
[Verified deadline implication](public_retirement.rs)

For finite weighted runs covering the threshold, let p and q be the laws of
these two bits for the two protected cases. The best test of the bits has
advantage exactly TV(p,q), half the sum of the four absolute cell-mass
differences. Even if each bit has the same marginal law, opposite correlations
can give advantage 1. For a test of the complete host history, let εᵢ bound
the difference in its conditional acceptance rates in cell i. The verified
upper bound is **TV(p,q) + Σᵢ min(pᵢ,qᵢ) εᵢ**. A deployment claim requires
bounds for the joint law and for every allowed test within cells of shared
mass, under each allowed host strategy. This uses observations already in the
host view and adds no disclosure. The finite-run theorem supplies no numerical
deployment estimates. [Verified host-test bound](public_retirement.rs)

The bound also applies when a host stops before readiness or before the
departure observation covers the threshold. Keep the full host history of each
such run and its weight in the original experiment. Let c be the probability
mass of any *identical full histories* established on both sides and set aside
once. Among the remaining runs, let pᵢ and qᵢ be the **unconditional** masses
in each of the four known cells. If εᵢ bounds the conditional acceptance gap
of a full-host test in a cell with positive mass on both sides, its overall
advantage is at most

    1 − c − Σᵢ min(pᵢ,qᵢ) (1 − εᵢ).

Setting c to zero needs no evidence of shared stopped histories. A missing
readiness bit or an unfinished observation earns no cell credit. A known bit
may still be visible to the host on those runs. The bound charges all of that
unclassified mass unless equality of full histories is established. The
proof constructs each conditional rate from accepted row weight. Cells
present on only one side need no conditional-rate assumption.

For example, if 10% of each arm stops and the remaining 90% has identical
complete histories, a host can still distinguish with advantage 0.10 if the
stopped histories reveal the arm. If half of that stopped mass also has
identical full histories, the bound falls to 0.05. These are finite-law
examples. Applying the result to simulation security requires the right-hand
law to come from one allowed causal simulator for every protected input and
host strategy. The examples supply no deployment probabilities.
[Stopped-run bound and sharp witness](public_retirement.rs)

For a fixed-budget candidate campaign, pass `--campaign DIRECTORY` to
`session.py launch` and to `canonical_candidate_replay.py`. Initialize the
private ledger with `audit_campaign.py init DIRECTORY PLAN` and keep it outside
the capture's shared mounts. Launch reserves a fresh output path, role and
profile before it reads the client or image. Preflight failures and interrupted
attempts keep their slots. After the capture and trace extraction return, the
launcher binds the result, session summary and public frames to the reservation.
Paired replay verifies those bindings and reports the two private attempt IDs
after the ordinary evidence checks succeed. The ledger stays with the host
auditor. The offer and protocol messages carry no campaign metadata.
The scorer still requires independently certified histories for any claimed
credit. A slot reservation alone establishes only that an attempt was allocated.
[Campaign ledger](audit_campaign.py) · [Candidate launcher](session.py)

A completed attempt can also be replayed when its counterpart failed. This
command replays one genuine attempt from its campaign.

```sh
python3 canonical_candidate_replay.py IMAGE VERIFIER CLIENT ENCODER RUN \
  --single-role genuine --candidate-profile specialized-worker-300-v1 --campaign DIRECTORY
```

Use `--single-role cover` for an addressed attempt and supply its reference
inputs as required by the capture. Each invocation runs the same image,
offer, enrollment, trace and role-specific checks as one arm of paired replay.
The private audit output identifies the slot, signed module, challenge hash,
setup, cutoff, instrumentation and readiness. It includes the joint
readiness/absence observation only if departure was monitored. The failed
counterpart retains its planned weight. Cross-attempt comparisons must still
match setup and instrumentation and check distinct modules and challenges.
An individual replay supplies one observed outcome and no conditional
full-history or deployment probability bound. [Replay entry point](canonical_candidate_replay.py)

One sufficient condition eliminates the departure contribution at this
threshold. If the guest timer starts strictly after host launch, completes
successfully, advances no faster than the host clock over its sleep, and
causes the observed retirement, the first completed absence report must fall
strictly after 300 seconds. If that reasoning covers every run on both sides,
the joint distance equals the absolute readiness-probability difference.
If it covers only some runs, adding each side’s probability of an early
absence report to the readiness difference still bounds the joint distance.
Early termination, timer failure and clock uncertainty require their own
evidence before applying this simplification. [Timer and probability lemmas](public_retirement.rs)

The enrolled x86 lifecycle has two routes to a poweroff request. A positive
fork result takes the parent through the timer. A negative result requests
poweroff immediately. A zero result enters the worker, which checks its parent
and may run the session. On ordinary return it exits through the lifecycle
epilogue. The machine check follows those branches from controller entry,
resolves calls in both image versions, and checks that the timed path actually
issues x86 syscall 230 with clock ID 1, relative flags and the remainder
pointer used on interruption. An authenticated response attributable to this
worker in this launch excludes failed fork as its retirement cause. A missing
session or a sample of host inventory alone does not establish that attribution.
The kernel's elapsed-time guarantee and the reason a host reported absence
remain separate premises. [Machine checker](check_public_lifetime_machine.py)

A weaker timing premise also helps. It suffices to bound exceptional histories
in which **both** readiness and early reported absence occur. For example,
suppose timely attribution and the clock argument cover every ready run apart
from exceptional mass at most ε in each arm. Early absence in runs without
readiness can have arbitrary probability. Write ΔR and ΔA for the signed
differences between the two marginal probabilities. Verus bounds the joint
distance by

    (|ΔR| + |ΔA| + |ΔR + ΔA|) / 2 + 2ε.

The first term alone is exact whenever the probability of observing both bits
set agrees across arms, including when it is zero. The theorem charges actual
row weights and gives no permission to discard failed starts or stopped runs
from a deployment law. The within-cell full-history term still applies.
[Exceptional mass and joint distance](public_retirement.rs)

For finite distributions of stopped runs, `gate_test_bound` gives a
quantitative version. If a coupling pairs mass `c` of the runs with the
same public gate opportunities, every test of the gate history has an
acceptance-probability difference at most `1 − c`. The workers may take
different private steps throughout. Applying this formula to hardware
requires a justified value of `c`; the local runs do not estimate it.
The full application also exposes observations beyond this gate history.
[Gate bound](service_supervisor.rs) · [Full stopped-game reduction](staged_joint_kernel.rs)

The absolute timer supplies an earliest wake time. At that time the gate
model admits both a prefix where the waiter has issued its poll and one
where the waiter is still asleep. The epoch, slot contents and absence of
a selected response are identical. If a host can observe the poll call,
and two protected inputs induce those respective prefixes with certainty
under the same public interaction, a single pre-receipt simulator must
assign one probability to the observed call. Its error on at least one
input is at least 1/2. More generally, for any observable pre-receipt
event whose probabilities on the two inputs are `p0` and `p1`, its worst
error is at least `|p1 − p0| / 2` when the simulator receives identical
public inputs. The gate witness establishes admissibility. It supplies
neither Linux host visibility of the enclave poll nor an input-dependent
deployment law. The same probability test can be applied to an observable
response prefix if those probabilities are established for that event.
[Gate witness and two-input bound](service_supervisor.rs) · [Common pre-release simulator](causal_host_test.rs)

With the full model and production clock offsets on ARM64 loopback TCP,
the serial pair yielded a timely eight-byte genuine answer and an
authenticated cover miss. Repeating the cover arm alone yielded the
authenticated cover reference and readiness one, with zero recipient stdout
bytes. Holding each evaluator until its client authenticated the miss gave
readiness zero in both roles. The peer confirmed each ciphertext receipt.
These are individual runs under the software test authority.
[Full-model run records](supervised-live-model-evidence.json)

#### Public enclave retirement lifetime

Add `--public-lifetime-seconds N` to the independently supervised stage
to build a service with a public post-fork lifetime. After a successful
fork, the parent sleeps for N seconds from its own entry to the timer.
On waking it requests SIGKILL for the exact unreaped child and calls the
existing shutdown controller. The parent takes this path even if the child
already exited. It neither waits for model completion nor samples child
status to decide when to request poweroff. The single-child hardening and
SIGCHLD setup keep the PID from being recycled before the stop request.
Denied poweroff retains the existing protected parking behavior.

A 300-second build is a separate x86 ELF. The duration covers startup,
admission, service work and receipt handling from the parent's timer entry.
An in-flight session can be interrupted, and an idle enclave occupies its
reservation until retirement or external termination. Actual wake, signal
delivery, transport close and physical shutdown are still observable where
the host interface permits. The 300-second variant has its own measured EIF
and policy. Select `--candidate-profile canonical-public-lifetime-300-v1`
in the image reproducer, both hardware launches, and paired replay.
Capture cleanup can terminate a still-running enclave after the exchange.
A host-initiated termination in that log cannot establish that the guest
timer expired. Hardware-signed execution remains outstanding.
[300-second image measurements](public-lifetime-300-image-evidence.json)

For a fresh pair, add `--observe-enclave-departure` to both
`session.py launch` commands. After a successful exchange and before the
harness calls cleanup, the host queries the Nitro inventory, with one second
between queries and a final query at or after 330 seconds from the host
launch request if the enclave is still listed. Each query has monotonic
start and end timestamps. An absent ID brackets its disappearance between
the start of the last query reporting presence and the end of the first
query reporting absence, assuming that the launch ID is unique and the
inventory accurately reflects membership. A final presence has no upper
bound on disappearance. The host may start observation after the deadline
if the exchange already took longer. Replay checks both arms used the same
observation policy and emits their intervals separately. These private
capture records concern host inventory and cannot identify the guest's
poweroff syscall, its cause or its exact time.
[Host observation and replay](enclave_departure.py)

The measured parent preserves the positive fork result across a 300-second
sleep, calls `kill(pid, SIGKILL)`, then issues the poweroff syscall on every
return from kill. A returned poweroff enters the park loop. The sleep routine
uses relative `CLOCK_MONOTONIC` requests and retries EINTR with the kernel's
returned remainder. Other sleep errors lead to an assertion failure in the
abort-on-panic service. These errors can interrupt the intended retirement
sequence. Binary controls changing the timer duration, child signal and retry
errno each fail the instruction check. [x86 instruction and relocation check](check_public_lifetime_machine.py)

For native x86 syscall 230 with clock ID 1 and flags 0, the enrolled
kernel dispatches to `__x64_sys_clock_nanosleep`. It copies and validates
the 16-byte request and records the non-null remainder pointer for native
copyout. The measured monotonic clock table selects `common_nsleep_timens`.
Relative requests bypass absolute time-namespace translation, reach
`hrtimer_nanosleep` in mode 1 and initialize the timer with per-CPU clock
base index 0. The 300-second request converts exactly. For a retry, Verus
proves the conversion preserves every positive signed 64-bit remainder
below 9,223,372,036 whole seconds. At or above that threshold the kernel
uses the maximum signed 64-bit duration, which still covers the remainder.

The enrolled guest kernel provides a conditional proof for the positive
remainder path. Its relative timer code adds the request to the arm-time
clock reading, adds slack and stores the deadline. Both additions saturate
at the signed 64-bit maximum. On interruption the checked path subtracts a
timer-base clock reading from the stored deadline. For every positive
signed 64-bit difference `ns`, Verus proves that the kernel's multiply and
shift sequence computes exactly `floor(ns / 1000000000)` seconds and that
the nanosecond field reconstructs the difference exactly. The native
copyout path copies the two fields in 16 bytes. Run
`python3 proof/v3-oblivious-inference/check_guest_sleep_remainder.py <bzImage>`
with the candidate's enrolled kernel. [Guest instruction check](check_guest_sleep_remainder.py)

This establishes that elapsed time plus the returned remainder covers the
request when the original deadline fits signed time, the stored timer and
its clock match across arming and sampling, the samples are ordered and
the copied remainder reaches the caller on EINTR. The checked return paths
carry the internal restart-block result (−516) into the saved syscall
register. When the kernel selects a signal for delivery, it changes that
register to −4 (`EINTR`). With no selected signal, the checked native
restart branch rewinds the instruction pointer and sets the syscall number
to 219 (`restart_syscall`). The native restart entry calls the saved
function, which initializes a new sleeper on the saved clock and uses the
saved hard deadline as both expiries in absolute mode. Signal-frame
restoration, preservation of restart state across re-entry and platform
clock behavior remain premises.

An internal wake can also return to the sleep loop while the task pointer
is still set. The checked loop then rearms the same sleeper in absolute
mode with its former soft expiry and the slack computed as hard minus soft.
A syscall restart uses the saved hard expiry with zero slack. Verus proves
by induction that every finite mixture of these two operations preserves
the original hard deadline and never advances the soft deadline to an
earlier time. The final completion or positive copyout therefore satisfies
the same elapsed-time inequality as a call with no internal rearms.

The wrapper reads the timer base, locks it and retries if the base pointer
changed. The cancellation path checks the running callback under this
lock. The inactive path checks the queued state, running callback, sequence
counter and base pointer. These checks rely on kernel synchronization,
consistent observations of the counter, and preservation of the timer and
saved restart fields across transitions.

For a successful sleep, the image check follows two paths. In the interrupt,
softirq and tick queue callers it checks the clock acquisition and sample
handoff instructions for `ktime_get_update_offsets_now`. The timer queue
adds the base offset to its clock sample and skips dispatch when that sum
is below the queued timer's soft deadline. At or after the deadline, it
can invoke the timer's callback. The sleep initializer installs
`hrtimer_wakeup`, which clears the task pointer before calling
`wake_up_process`. The sleeper returns zero when it observes that cleared
pointer. The other checked path returns zero when the hard deadline minus
the sampled time is already nonpositive. Verus proves that either deadline
comparison covers the requested duration, given a representable requested
deadline and a guest finish time at least as late as the checked sample
in the timer's clock domain. End-to-end use of the same timer and clock,
integrity of the task marker during concurrent execution, and delivery of
the kernel result to the caller remain premises.

The checked timer model then gives
a lower bound of 300 seconds of guest time on normal retirement and admits
arbitrarily long delays. If the enclave disappears by host time `U` after
launch, retirement due to this timer requires
`300 seconds ≤ rate × U + uncertainty`. This requires the host observation
to enclose the completed guest sleep, with the supplied bound on guest clock
advance. Replay reports the minimum additive uncertainty needed at equal
rates. For example, absence by 298 host seconds requires at least two seconds
of uncertainty under that hypothesis. A final presence leaves the field
unset. A zero value cannot identify what caused departure.
[Timer and cross-clock proof](public_retirement.rs)

The one-second Linux adapter tests passed natively on ARM64 and under
x86-64 musl user-mode emulation. In an x86 trace the timer thread made
four monotonic sleep requests: one second initially, followed by remainders
of approximately 899, 799 and 697 milliseconds after three directed signals.
The test checked elapsed time through normal return. No enclave or reboot
was used for this control.

The staged lifecycle verifier checks confinement with the new retirement
branch. Controller tests exercise it with an exited, pending or failed
worker wait. To exercise the Linux adapter, stage a disposable one-second
variant, append `test_public_lifetime_linux.rs` to its
`tee/nitro/src/bin/service.rs`, then run
`cargo test --offline --locked -p confined-nitro --no-default-features --features service --bin nitro-service public_lifetime_linux`
from its `tee` directory. The test owns both child processes and leaves the
poweroff syscall outside the test.
[Staging implementation](stage_public_lifetime.py) · [Linux process control](test_public_lifetime_linux.rs)

The production service now characterizes every returning outcome. A confirmed
result is equivalent to consuming exactly the request frame followed by the
36-byte framed digest of the emitted response. A partial digest, a malformed
length, or a full-length wrong digest fails confirmation. The runtime control
feeds the actual server reader all receipt prefixes and checks its cursor,
including a valid receipt followed by another frame.
[Production responder](issued_v3_handler.rs) · [Server receipt controls](check_receipt_projection.rs)

The cutoff proof uses the two roles’ distinct sources of private bytes.
The genuine role can register the qualifying authenticated wire response.
The cover uses its successful local receipt to qualify a ticket and freezes
the bounded Qwen record supplied by its protected worker if registration
was timely. Once the validated notification has been stored and the
enrolled publication wait has completed, bytes consumed by a stopped
cover reader form a prefix of that worker’s decoded answer. If the prompt,
weights and cancellation outcome agree, this is a prefix of the answer
derived from the genuine record as well. The stronger prefix certificate orders the receipt sample, store, timer issue
and elapsed return before each gate observation. It uses event order to
resolve ties on the monotonic clock. Registration, timer outcomes and the
times of the two readers still require a deployment law.
[Exchange, cutoff and stopped reader](response_slot_handoff.rs)

The forwarding observer can replay the exact prefixes of the 50-byte
response and 36-byte digest receipt that each local socket has returned.
A pending call contributes its demand as an upper bound until its return
is observed. In the half-close archive, local sends covered the entire
receipt while the onward VSOCK transfer recorded zero receipt bytes.
The relay evidence covers its own sockets and alone leaves endpoint
acceptance open. [Prefix replay](relay_response_prefix.py) · [Half-close control](test_relay_response_prefix.py)

At a service read cut the consumed receipt bytes must already have been
accepted on that connection’s VSOCK writer. A parent observation later than
the service read bounds it. An earlier parent observation also suffices
if the writer already closed. A short, open writer can still complete.
The optional signed-launch relay audit covers 13 archives with raw traces.
Eleven record zero onward receipt bytes and two record 35. In every case
the final closed stream excludes server confirmation; the TCP observer’s
local send may still be complete. A parent write of 36 bytes alone leaves
server consumption open. For a signed archive, the replay option
`--after-parent-exit` reports the final upper bound separately from the
two per-thread prefix samples. It uses the validated shutdown, socket
closures and thread exits. [Two-hop proof](response_transport_prefix.rs)

There is a second way to certify the evaluator contribution for an
adaptive trial. Compare the actual and selected evaluator outputs at
each admission that the original execution reaches before its stop.
If these outputs agree, the receipt-time simulator reproduces the
entire isolated continuation, with the same private reader, host actions,
and exact public rows. Overlength attempts, a stop before admission,
and attempts after the latch closes never invoke the evaluator. For a
finite coupled law the probability of reaching a differing evaluation
bounds the contribution of this substitution to every final test.
This evidence is for the proof only. The simulator receives the
existing online disclosures. Other deployment substitutions retain
their own costs. [Reachable admissions and finite-law bound](checked_receipt_epoch.rs)

An ARM64 control ran the pinned 1.19 GB Qwen checkpoint through sealed
direct preparation and decoded the 16-byte record
`56334131000000020000d18d0000696f` into `Прив`. Addressed reads returned
1, 3 and 4 bytes followed by EOF. This control uses an ARM64 reference
executable and a local sender with the archived receipt as input. It
exercises the model-to-recipient path independently of fresh x86 Nitro
attestation. Run `python3 check_arm64_direct_checkpoint.py replay` from
this directory to verify the retained evidence.
[Replay and capture](check_arm64_direct_checkpoint.py) · [Captured control](arm64-direct-checkpoint-fixture/control.json)

### Send timing under exclusive ownership

For the selected read, the two arms can have different private schedules.
In each active epoch, compare the position of the first successful
dispatcher enqueue with the position of the last earlier enrolled read
that would remove a pending packet. Count an absent event as position
zero. The packet is waiting exactly when the enqueue position is greater.
An empty read before enqueue, a read that consumes the packet, a stopped
sender, a failed send and teardown are all covered. These are positions
in one arm's event order. Clock samples and syscall entry times alone
need additional evidence to establish that order.

The verified comparison uses each arm's own order, including its own
number of prior operations. For the receipt field, both arms must either
produce no new release, or both qualify and disclose the same exact
sample. A failed copy, an inadequate clock sample, or an already
disclosed receipt can suppress a release. The application bound accepts
this comparison directly. If only bounds on the two event positions
are known, they suffice whenever they determine which event came last.
Overlapping bounds can leave the answer open.
[Order refinement and paired receipt criterion](receipt_time_profile.rs)

For the first unlink, there is a simpler test. If no prior operation
removed a notification, the active queue holds a packet exactly when
the dispatcher has successfully enqueued. Earlier empty attempts may
differ in count or timing. A failed copy after unlink consumes the
packet and must be treated as a prior removal. At a cut where both
arms satisfy the first-unlink condition, the sum of their probabilities
of missing admission or retiring by the cut bounds the chance of unequal
occupancy. No estimates of earlier empty reads are needed for that bound.

At a fixed reached cut the occupancy comparison also admits a probability
bound using separate marginal measurements. Give each arm its own
positive event-position threshold. Count a retired epoch's admission as
absent. To certify that both queues usually hold a packet, add four
probabilities by counting admission below threshold and the previous
read above threshold in each arm. Outside this union both packets
are pending.
A positive position belongs to just one operation, so both events
cannot tie there in the same arm. To certify that both queues are
usually empty, use admission above threshold and the previous read
below threshold instead. Either sum bounds the chance of unequal queue
occupancy for any coupling with the given marginals. The thresholds can
be chosen to minimize the sum.

For example, if at the same reached cut each arm has admission below
its threshold with probability at most 0.1% and its previous read above
threshold with probability at most 0.2%, the occupancy mismatch is at
most 0.6%. These rates illustrate the calculation. Applying it needs
marginals for the same strategy and reached history, including misses
and retirement. For the fresh receipt field, add the probability that
both queues hold a packet but the qualification or exact release differs. Two empty
queues contribute zero to that field. Other observations still enter
the application bound.
[Finite-law occupancy bound](receipt_time_profile.rs)

#### Sharp bound for a single occupancy observation

At the same reached public history, let `p` and `q` be the probabilities
that the two queues hold a packet. A host observing only occupancy has
optimal distinguishing advantage `|p-q|`. This can be smaller than the
chance of disagreement under a particular pairing of private schedules.

When only finite admission and read marginals are known, the
[exact evaluator](occupancy_bounds.py) computes the smallest and largest
possible pending mass in each arm. It pairs positions with the supplied
marginal weights, permits a tie only at zero, and scores each pair by
whether admission came after the read. For each extremum it checks a
feasible assignment and a matching upper bound from row and column
potentials. Thus the endpoints are sharp given only those marginal
and support constraints. Additional constraints on deployment histories
could tighten the intervals further. For intervals `[l,h]` and `[L,H]`
the largest possible occupancy advantage is `max(h-L,H-l)`.

Run `python3 proof/v3-oblivious-inference/occupancy_bounds.py marginals.json`.
For example, this input assigns half the mass to each positive position.

```json
{"left":{"admission":[[1,1],[2,1]],"read":[[1,1],[2,1]]},
 "right":{"admission":[[1,1],[2,1]],"read":[[1,1],[2,1]]}}
```

The diagonal is impossible, so exactly half the mass is pending in each
arm and the occupancy advantage is zero. Each entry gives an ordinal and
an integer mass. A deployment claim needs the underlying probabilities
or justified uncertainty bounds. A frequency table alone describes its sample.

For a test of the whole continuation, let `e0` and `e1` bound the
conditional acceptance gaps given empty and pending respectively, wherever
both arms have positive probability. Splitting acceptance by occupancy
bounds the gap by `|p-q| + min(1-p,1-q)*e0 + min(p,q)*e1`. This allows
the timing and failure distributions to depend on occupancy. In the
example, conditional gaps of at most 2% and 4% give a 3% continuation
bound. These rates are illustrative. To apply the result to a stopped
application test, account separately for reaching the history and cover
all observations in its continuation, including exact timing within the
agreed disclosure model. [Verified continuation inequality](receipt_time_profile.rs)

The continuation calculation also accepts **intervals** for the true pending
probabilities. At one reached history, suppose the real arm is 49–51%
pending and the simulated arm is 49.5–50.5% pending. With the illustrative
2% empty and 4% pending conditional gaps above, the sharp continuation
bound across both intervals is **4.46%**. The evaluator accepts the following input.

```json
{"left":{"pending_interval":["0.49","0.51"]},
 "right":{"pending_interval":["0.495","0.505"]},
 "continuation_gaps":{"empty":"0.02","pending":"0.04"}}
```

For the ordering `p >= q`, the bound is `p-q+(1-p)*e0+q*e1`.
It increases with `p` and decreases with `q`. Evaluate it using the
upper real and lower simulated endpoints, then reverse the arms and take
the larger result. The maximizing orientation can be realized with the
larger pending rate on the first arm. In that orientation a test with
acceptance rates `(e0,1)` on the first arm and `(0,1-e1)` on the second
(empty, pending) attains the bound. This establishes sharpness given only
the intervals and conditional gap caps. An omitted cap within
`continuation_gaps` defaults to 1, allowing arbitrary behavior in that
stratum. Omitting the pending cap in the example still gives **51.98%**
using evidence about empty queues alone plus the two occupancy intervals.
The caps must cover the same test
and reached history in both arms. If intervals come from sampled runs,
their joint coverage under the claimed strategy needs separate justification.
[Verified interval bound](receipt_time_profile.rs)

#### From a reached history to the whole stopped test

The two arms may reach the chosen history at different rates. Add
`"reach_lower":{"left":"0.90","right":"0.80"}` to the example above
if at least 90% of real runs and 80% of simulated runs reach that history.
With the stated occupancy intervals and both conditional gap caps, the
upper bound for the **whole stopped test** is **22.408%**. The calculation
allows arbitrary observations on every execution outside the chosen history,
including a host that stops before receipt. All rates in this example are
illustrative.

Use the same strategy, public decision rule and stopping test in both
arms. Count every execution in the reach denominator. The occupancy
intervals describe runs reaching the cut. Each gap cap covers acceptance
of the full test conditional on reaching the cut in that queue state. For
one exact public history the preceding transcript is already fixed. If a
cut groups different histories, those caps must also cover differences in
the earlier transcript and the host's retained state within each group.

For reach lower bounds `a,b` and conditional pending rates `p,q`, the
common empty mass is at least `min(a*(1-p),b*(1-q))` and the common
pending mass is at least `min(a*p,b*q)`. Multiply these by `1-e0` and
`1-e1`, respectively, and subtract their sum from one. The remaining
mass covers every way an unrestricted test could distinguish the arms.
The sum of these two credits is concave in `p,q`, since each minimum
of affine functions is concave and each multiplier is nonnegative.
Its minimum over the intervals occurs at a corner. The evaluator checks
all four. A zero reach bound gives zero credit without conditioning on
an impossible event. To claim application security the bounds must hold
for every allowed strategy and test. [Stopped-test certificate](read_risk.rs)

The paired execution proof can also credit an early stop directly. It now
allows each arm its own finite tape of execution choices, with its original
length. At a shared history the environment either requests another step
or stops. If it stops, the final test sees exactly that history in both
arms, regardless of either unused tape suffix. If it requests another
step and just one tape has ended, the pair incurs the full mismatch cost.
If both can advance, the proof compares the entire next observation and
addressed replies, including the receipt-time rule, then repeats the check.

For example, a test that stops after the first matched observation needs
one step from each arm. One tape may end there and the other may contain
ten more choices. That pair contributes zero even if the unused choices
depend on the input. A test that continues and observes an extra row on
only one arm can distinguish these executions by their final lengths.
For a normalized pairing with the original execution laws as marginals,
the total weight of uncertified pairs bounds the stopped-test advantage.
This argument needs no estimate of the probability with which a strategy
chooses to stop on a given matched history. It still needs evidence for
the observations up to that stop and for the pairing's marginals.
[Separate execution tapes and stopped application theorem](receipt_time_profile.rs)

#### Credit for a partial assignment of stopped trials

The two original execution laws may be supplied separately. Identify disjoint
trial outcomes in each arm and lower-bound their unconditional masses. On a
pair that passes the stopped receipt audit, assign mass up to the unused
capacity of each endpoint. A trial can split its capacity among several
matches. If the assigned mass totals `M`, the whole stopped test has
advantage at most `1-M`. The original laws can distribute their remaining
mass arbitrarily. This follows by applying the transport inequality to the
original acceptance rates. Each assigned unit has the same test outcome on
both sides. [Partial assignment theorem](receipt_time_profile.rs)

For example, suppose eligible real trials A and B have mass at least 1/2
and 1/4, and eligible simulated trials X and Y have mass at least 1/4 and
1/2. Suppose A matches X or Y and B matches X. Assigning A to Y and B to X
certifies 3/4 of the mass and gives an illustrative advantage bound of 1/4.
Run `python3 proof/v3-oblivious-inference/stopped_assignment.py certificate.json`
with the following input.

```json
{"left":{"A":"1/2","B":"1/4"},"right":{"X":"1/4","Y":"1/2"},
 "audited_pairs":[["A","X"],["A","Y"],["B","X"]]}
```

The evaluator checks both capacity budgets and optimality for the supplied
pairs. Each listed edge needs independent evidence that the complete stopped
histories match under the same strategy and test, including receipt timing and
addressed replies. A name or a matching readiness bit supplies no such evidence.
Use exact trial atoms, or justify the audit for all mass assigned between
grouped outcomes. The numerical floors and edges above are illustrative.
[Exact assignment evaluator](stopped_assignment.py)

A group can now earn credit even if only some of its trials pass the audit.
Supply a lower bound on the group's unconditional probability and lower
bounds on the disjoint trial probabilities **conditional on that group**.
Their products bound the corresponding original trial masses by the
definition of conditional probability. This permits arbitrary dependence
between reaching the group and the subsequent outcome. A zero group
floor earns zero credit. Groups serve only to organize the proof evidence.

For example, suppose at least 4/5 of real runs and 9/10 of simulated runs
reach a cut. Within those groups at least 3/4 and 2/3, respectively, belong
to a particular audited trial in each arm. Both joint mass floors are 3/5.
If those two trials have matching complete stopped observations, the whole
test's advantage is at most **2/5**, even if every other run behaves
arbitrarily. The word `early` in this illustrative input identifies the
trial. A shared time bucket alone cannot justify its audit.

```json
{"left":{"cut":{"mass_floor":"4/5","conditional_floors":{"early":"3/4"}}},
 "right":{"cut":{"mass_floor":"9/10","conditional_floors":{"early":"2/3"}}},
 "audited_pairs":[[["cut","early"],["cut","early"]]]}
```

The evaluator assigns the resulting joint masses across all listed pairs.
It checks disjoint-group and conditional mass budgets separately. Overlapping
groups must first be partitioned to prevent double counting. Each conditional
floor needs evidence from the named group's original execution law.
[Verified capacity implication](receipt_time_profile.rs)

When the conditional outcome rate is unavailable, the evaluator also accepts
a lower bound on the event's frequency **across all original runs**. If the
group has mass at least `g` and the event has mass at least `e`, then at
least `max(0,g+e-1)` belongs to their intersection. At most `1-g` of the
event can occur outside the group. This floor is sharp for a single pair of
marginals because the events can overlap as little as the formula permits. When both
kinds of evidence cover an outcome, the evaluator takes the larger floor.

For example, keep the group reach floors of 4/5 and 9/10. If 3/4 and 2/3
are **unconditional** event floors in the respective arms, the joint floors
are 11/20 and 17/30. The corresponding audited pair covers at least 11/20,
giving a **45%** stopped-test bound. The conditional example above used the
same numerals with different denominators and gave 40%.

```json
{"left":{"cut":{"mass_floor":"4/5","marginal_floors":{"early":"3/4"}}},
 "right":{"cut":{"mass_floor":"9/10","marginal_floors":{"early":"2/3"}}},
 "audited_pairs":[[["cut","early"],["cut","early"]]]}
```

Within each arm both marginals must describe the same original law,
strategy and stopping rule, including misses. The event must have a
definition on all those runs. Separate observations may supply the two
floors if their joint validity is justified. Events may overlap outside
the group. The intersections that receive separate assignment credit must
be disjoint within it and each credited pair must pass the stopped audit.
[Finite-law intersection proof](receipt_time_profile.rs)

A non-consuming queue probe illustrates the limit. Suppose one arm
enqueues immediately before a public probe and the other immediately
after it. Both can return the same bit with the same eventual receipt
sample. The probe sees a waiting packet in just the first arm. A test
that stops at the probe has probability gap 1 on this deterministic
pair of schedules. The full proof therefore still compares intervening
polls, wakes, dispatch timestamps, failures and addressed replies. The
example is a worst case allowed by ownership alone.
[Verified intervening-poll example](receipt_time_profile.rs)

**Privacy deficiency.** A host can use the timestamp and its relationship
to its own previous public actions to infer information about the prompt,
tokens, status or protected runtime beyond the readiness bit. Even a
one-bit secret may be disclosed perfectly. This target gives no bound on
that inference. The host's current observation capability is unchanged.
The change grants the same observation to the simulator at the same point.

**Proof consequence.** The protected functionality supplies the genuine
receipt event online. Its causal receiver state may depend on the private
input and execution randomness. The simulator proposes the current public
operation using the previous prefix, obtains the release, and echoes its
timestamp once. It may use the stamp for later decisions. From an empty
epoch (no bit and no previous receipt), the Verus step relation preserves
the public view and the genuine addressed replies for every finite adaptive
stop under the isolated application's remaining contracts. This yields
conditional advantage 0 in the weakened profile. No separate equality
of the arms' independently generated receipt-time distributions is needed.
A cover run's observed time cannot stand in for the genuine event source.
[Trusted functionality, simulator and stopped application theorem](receipt_time_profile.rs)

**Deployment obligation.** The ideal interface must deliver that event
faithfully at the observable receipt cut, including its order relative to
host actions and stops. Other visible events must still be simulated
online with their correct correlations. This includes dispatch, any
earlier poll or enqueue, subsequent payload and hangup, other clock
readings, failures and resource effects. An offline comparison conditioned
on the eventual receipt time cannot guide actions taken before receipt.
For a fixed adaptive strategy with faithfully matched finite leakage
marginals, the verified residual bound is the probability-weighted
conditional advantage for the remaining transcript. The permitted
timestamp contributes no separate mismatch fee. This accounting does
not assume independence between the receipt and the rest of the view.
There is also a bound for a deployment whose stopped receipt distributions
may differ. Couple finite trials with the actual real and ideal execution
laws as marginals. Follow the common history until the first unequal row
or the adaptive stop. Charge a difference in the fresh receipt field
(including receipt versus absence) to the receipt source. Otherwise charge
an unequal row to the remaining public observations or addressed replies.
Every stopped test's advantage is at most the sum of these disjoint
probabilities. If the genuine receiver supplies identical releases at
every reached common prefix, only the second probability remains. For
example, an earlier poll discrepancy can cause one strategy to stop before
receipt. That trial is charged once at the poll, even if only one final
history contains a timestamp. Applying this theorem numerically requires
a coupling or upper bounds valid for the deployment and strategies claimed.
[Common-prefix classification and finite-law bound](receipt_time_profile.rs)

The live dispatcher capture receiver now checks the first datagram before
setting its receipt event or making the sample available to the addressed
consumer. Both the genuine and cover paths require a single byte, 0 or 1,
and a receiver clock sample at or after the public dispatch target (cutoff
plus 100 ms). An early or malformed first packet fails the capture. A later
packet cannot repair it. For this receiver rule, the permitted timestamp
field is empty at every earlier cut in either arm, for arbitrary readiness
bits, packet contents and receive delays. This removes the receipt-field
comparison before the target. Raw arrivals, errors, stops and other fields
remain in the first-difference bound.

The x86-64 capture receiver enables Linux `SO_PASSCRED` and
`SO_PASSPIDFD` before binding the socket. Before admitting input, the
launcher opens a pidfd for its child while the child is still unreaped,
checks its thread-group ID with `PIDFD_GET_INFO`, and records the pidfs
inode. The receiver samples the clock immediately after the one `recvmsg`
that supplies the byte, sender credentials and sender pidfd. It signals
receipt only after both the numeric PID and the independently read pidfd
inode match enrollment. Missing or truncated credentials end the attempt.
The same rule admits a queued packet from the original process if its
credentials and pidfd remain available after exit. A foreign first packet
can still suppress a later genuine notification.
[Receiver](checkpoint_observer.py) · [Credential decoding](notification_receiver.py)

Under the 64-bit Linux pidfs identity contract for one boot, a different
process with a reused PID contributes zero receipt timestamps. Verus
derives this from the distinct process keys, independently of the numeric
PID assignment. The remaining assumptions concern kernel attribution of
the credential subject, enrollment of the intended child, integrity of
the enrolled binary and its send path. Host-visible descriptor operations,
credentials, timing and failures remain in the residual view. The only
permitted additional release is the timestamp. Strict replay with
`--require-receipt-process` checks both recorded inode values and the PID.
The older `--require-receipt-sender` check still accepts numeric-PID evidence.
[Receipt support proof](receipt_time_profile.rs) · [Linux pidfd inode identity](https://www.freedesktop.org/software/systemd/man/258/sd_pidfd_get_inode_id.html)

For the two pinned dispatcher clients, the executable check follows both
successful latch-load paths through the copy to the outgoing stack byte,
mutex release, and the call into libc. It checks the panic-state helper
and optional futex wake and tracks the arguments down both libc paths
that reach a kernel send. Both issue x86-64 `sendto` on the supplied
socket, with the copied byte's address, length one, the nonblocking flags
and a null destination. This establishes the outgoing byte for a send
by this callback under ordinary ABI, memory and syscall semantics.
[Native callback check](check_public_dispatcher.py) · [Syscall argument check](check_dispatch_send.py)

For a FIFO in which the dispatcher's genuine packet carries the latched
bit, Verus compares the live receipt candidate with a receiver that knows
which queue entry came from the dispatcher. At a qualified read at or
after the target, they differ exactly in two cases. A genuine entry loses
its matching credentials, or a foreign entry carries matching credentials
and a valid one-byte value. The latter includes another thread in the
enrolled process using the socket. Thus attribution needs to exclude or
bound only such a competing first entry. The theorem does not require
the absence of all other local traffic. A wrong first packet can still
suppress delivery or change the rest of the observed history. The
latched decision's correctness, the exclusive origin of an accepted
entry, and the physical FIFO and timing laws remain deployment obligations.
[First-datagram comparison](receipt_time_profile.rs)

For two captured runs, the enrolled coordinator, private worker and
dispatcher together made nine recorded `sendto` calls per run. Only the
dispatcher requested or returned one byte, on TID 15 in the genuine run
and TID 17 in the cover run. This check includes every descriptor and
counts failed one-byte attempts and one-byte short returns conservatively.
If the received byte came from one of these recorded calls, the verified
counting argument identifies the dispatcher call uniquely. It needs no
clock comparison between threads. The real trace omitted `write`, and
the cover coordinator performed a one-byte `write` on a different fd.
Other send mechanisms, unobserved calls, and runs outside these captures
still need an origin argument. These observations supply no population
frequency or worst-case probability.
[Genuine send records](pidfd-receipt-genuine-fixture/dispatcher-sends.json) · [Cover send records](credentialed-cover-fixture/dispatcher-sends.json) · [Origin proof](receipt_time_profile.rs)

To extract these records from a completed raw run, run
`dispatcher_sends.py RUN` and store its JSON output as
`dispatcher-sends.json` with the replay fixture. Pass
`--require-dispatcher-send-census` to replay to require the recorded
three-task topology and unique candidate. The extractor reads the
per-task tracer files and omits buffer contents and pointer values.
[Trace extractor and replay checks](dispatcher_sends.py)

For the pinned cover coordinator, the local-ticket call duplicates fd 0
with `F_DUPFD_CLOEXEC`, stores the returned descriptor and passes it
to the first one-byte `write`. The native check follows the successful
duplication and the write adapter in this executable. The addressed
launcher supplies one end of its Unix stream socketpair as child stdin.
Enrollment compares the child's fd 0 socket inode with the retained
endpoint, checks the socket types, and records the distinct notification
receiver inode. Strict replay (`--require-ticket-endpoint`) requires a
matching process identity and exactly the ticket write on the coordinator
among the three tasks' recorded `write` calls.
[Native ticket check](check_ticket_write.py) · [Endpoint and write checks](ticket_endpoint.py)

A new non-debug Nitro run replayed a positive addressed Qwen response.
The child's stdin and the inherited ticket endpoint both had socket inode
6474547 at enrollment. The coordinator's one-byte write on fd 3 was the
only recorded `write` in the three client tasks. The dispatcher made the
only one-byte `sendto` and the received pidfd identity matched enrollment.
[Ticket endpoint and write replay](ticket-endpoint-cover-fixture/replay.json)

The destination argument now needs two file lookups. Given stream stdin at
enrollment, a successful duplicate copies stdin's destination at duplication.
At write lookup, a public datagram route is possible exactly when the most
recent effective binding of the duplicate selects that route, or the duplicate
has retained a public route already selected on stdin before duplication.
Changes to unrelated descriptors and changes after write lookup can be
arbitrary. The enrollment sample and raw syscall trace do not themselves
show every intervening binding. This leaves a descriptor-rebinding obligation
and other publication mechanisms in scope.
[Verified lookup rule](receipt_time_profile.rs)

The addressed cover receiver can also establish the write destination from
the receiving end. It records the local ticket byte with kernel sender
credentials and a pidfd, samples the monotonic clock immediately after
the read, then checks for EOF after the client finishes. This evidence
concerns the local exchange. Only the separate public notification's
timestamp is supplied to the simulator. The EOF check is retrospective.

Suppose the peer exclusively observes the complete lossless stream through
EOF, each successful call delivers its accepted bytes to one destination,
and the dispatcher obeys its public timer. If exactly one byte reached
the peer, the transfer supplying it accepted exactly one byte. If the
receipt precedes the dispatch target strictly, the dispatcher could not
have issued that transfer. The client census leaves exactly one recorded
candidate, the coordinator's write. If that byte came from a covered
call, the write therefore reached the ticket stream even if descriptors
changed between enrollment, duplication and write. Without origin
coverage the theorem also permits an untraced producer. Matching a pidfd
identifies the process under the kernel credential contract and leaves
other publication mechanisms within that process in scope. A receipt
at the target or later leaves the dispatcher timing argument unavailable.
[Verified byte conservation and origin classification](receipt_time_profile.rs)

Strict replay with `--require-ticket-stream` checked a positive addressed
cover exchange on non-debug Nitro. The local receiver observed the ticket
99,482,160 ns before the public dispatch target and subsequently read EOF.
The local ticket and public notification both carried enrolled process
key 3405092. The private Qwen response replayed successfully. This
interval certifies ordering in this execution only.
[Credentialed stream replay](ticket-stream-cover-fixture/replay.json)

The Linux observer can also identify the file at the write itself. From
the host PID namespace it opens a pidfd for the coordinator, matches the
enrolled process key, and pins its fd 0 socket inode with an `O_PATH`
reference. While the inode is pinned, the observer checks that both
ends of the established Unix stream report the other as their peer.
The harness keeps its original receiving endpoint open throughout, so
the inode comparison also covers the interval between enrollment and
pinning. In a private tracefs instance the observer selects the coordinator's
write entry, `vfs_write` file argument and syscall exit. Strict replay
with `--require-ticket-vfs` requires exactly that ordered triple, the
enrolled device and inode, the ticket descriptor from the coordinator's
call census and a one-byte return. The probe records file metadata
without reading the user buffer. To collect the JSON, run
`ticket_vfs.py HOST_PID SESSION/ticket-endpoint.json` with host tracefs
access in the client network namespace after enrollment and before the
ticket write. A live socket control accepted the original stream and
rejected a child that rebound the same descriptor to a datagram socket
after the probe was armed.
[Observer and replay check](ticket_vfs.py) · [Linux kprobe event interface](https://docs.kernel.org/trace/kprobetrace.html)

Under ordinary Linux socket write semantics and faithful kernel tracing,
the resolved file identifies the coordinator's destination even if other
tasks rebind descriptors. If the peer also observes one byte in total on
the complete lossless stream, this successful write accounts for that
byte. All other producers together can then contribute zero accepted
bytes to the stream, including producers absent from the syscall census.
This proof needs neither an early receipt nor a bound on dispatcher
delay. Identifying the source of the separate public datagram still
requires evidence about that path. Trace-induced delays and any trace
data available to the host remain part of the deployment comparison.
[Verified origin from the resolved file](receipt_time_profile.rs)

In the non-debug Nitro capture the coordinator entered `write(3, …, 1)`,
Linux resolved device 9, inode 6553419, and the syscall returned 1.
The pinned stream was connected to the retained peer at inode 6553418.
The peer observed one ticket byte followed by EOF, and strict replay
verified the positive private Qwen delivery.
[Resolved file and application replay](ticket-vfs-cover-fixture/replay.json)

For a successful public notification send, the host can now observe
the destination queue *inside* the dispatcher's syscall. The observer
matches the enrolled process and the dispatcher's namespace TID, opens
a thread pidfd, and checks that the send, enqueue, receiver wake and
successful return precede that thread's exit. It compares the queue
passed to `skb_queue_tail` with the woken socket's receive queue, using
the member offset from the running kernel's BTF. The woken socket's
device and inode must match the receiver retained by the harness.
The stored record omits kernel addresses and the byte's contents.
Strict replay with `--require-dispatch-enqueue` binds the result to the
call census, receiver enrollment and packet credentials. To collect the
record run `dispatch_enqueue.py HOST_PID HOST_DISPATCHER_TID SESSION` on
the host after dispatcher enrollment and before its timer expires.
[Collector and replay check](dispatch_enqueue.py) · [Linux Unix datagram send path](https://github.com/torvalds/linux/blob/v6.18/net/unix/af_unix.c#L2177-L2186)

The receiver consumes one datagram, then checks for an empty queue after
client exit. For that completed history, start with the dispatcher's
packet in the queue and follow its membership through the final check.
If the selected read took another packet, some other operation must
have removed this particular dispatcher packet. This allows arbitrary
insertions, reordering and removals of other packets, including sends
outside the traced syscall family. Under faithful kernel observations,
ordinary datagram semantics and no other removal of the dispatcher
packet, the verified receipt-time rule therefore uses the dispatcher's
latched byte. Queue membership identifies a packet instance, even when
two datagrams carry identical bytes. The post-exit empty check is audit
evidence. An adaptive stop before that check still needs a causal bound.
[Queue membership and receipt-time theorem](receipt_time_profile.rs)

For an adaptive stop, the same argument bounds the contribution from
packet origin without waiting for a future empty read. On a finite
weighted law for the stopped experiment, charge a trial once if the
enqueue is uncertified by the cut, if another operation removed that
packet, or if the packet is still queued. For tests whose outcomes agree
when the selected packet is the dispatcher's, the absolute probability
gap is at most the combined mass of those cases. A certified cut can
exclude the dispatcher packet from the remaining queue even when other
packets remain. Applying the bound to Linux requires a justified law
for the strategy and deployment, including the unaudited trials. Timing,
failures and other transcript differences retain their own obligations.
[Verified stopped origin budget](receipt_time_profile.rs)

On non-debug Nitro, strict replay matched a one-byte dispatcher enqueue
to receiver inode 6515590 in the addressed cover run. Readiness was 1
and the private Qwen response replayed successfully.
The genuine client separately enqueued one byte to receiver inode
6579897 and strict replay accepted readiness 0. The runs use different
public cutoffs and establish individual enqueue destinations.
[Cover replay](dispatch-enqueue-cover-fixture/replay.json) · [Genuine replay](dispatch-enqueue-genuine-fixture/replay.json)

A second audit establishes origin at the selected receive. It pins the
enrolled dispatcher and reader tasks, duplicates the receiver descriptor,
and observes a non-consuming poll to locate that socket's receive queue.
From the arming marker to the selected copy it traces insertions on that
queue across tasks. It binds the copied buffer to the receiver's
`recvmsg`, resolved socket, offset, one-byte copy, and one-byte return.
The last insertion of that buffer before the copy must be inside the
dispatcher's one-byte send. The two observations compare kernel addresses
locally. The stored report contains task and socket identities, counts
and the descriptor. The simulator still receives only the previously
authorized receipt event at its original cut.
[Receiver queue observer](receipt_queue.py)

Address reuse is allowed. Two distinct live packet buffers cannot occupy
the same address at once. If the copy came from a different instance at
the dispatcher's address, that instance would have to be allocated after
the dispatcher's enqueue probe and inserted into the receiver queue
before the copy. That would produce a later matching insertion. This
argument requires faithful task, socket, and event-order attribution and
coverage of the selected packet's insertion on the running kernel path.
A redirection or reinsertion path that bypasses the probe still needs
separate coverage. The queue may start nonempty and retain other packets.
No observation after the successful receive supplies the origin argument.
Run `receipt_queue.py HOST_PID HOST_DISPATCHER_TID READER_PID READER_TID SESSION`
alongside the dispatcher enqueue observer and save its JSON as
`receipt-queue.json`. The session records the reader's enrollment in
`notification-reader.json`. Strict replay uses `--require-receipt-queue`.
A live control queued two datagrams carrying identical payloads and
accepted only the read of the dispatcher's packet.
[Ordinary Linux Unix datagram path](https://github.com/torvalds/linux/blob/v6.18/net/unix/af_unix.c#L2177-L2186) · [Verified buffer lifetime argument](receipt_time_profile.rs)

For a finite coupling with the actual execution laws as marginals, the
application theorem charges each trial at most once through its adaptive
stop. At each reached common prefix, the remaining public observations
and addressed replies must agree, and the receipt field must either be
absent in both arms or pass the copy witness and online disclosure rule.
For a release, the comparison uses the authorized genuine clock sample
at that cut, the enrolled process credentials and the actual latched
byte. It assumes faithful delivery of that sample to the ideal interface.
The test advantage is bounded by the probability of a trial failing any
of those checks. This lets the proof use a successful receipt immediately,
including when the host stops there. A Linux deployment bound still
needs a justified probability for missing evidence and other differences
over the claimed prompts and strategies. Instrumentation overhead and
host-visible probe effects belong in that comparison.
[Stopped application bound](receipt_time_profile.rs)

Strict replay on non-debug Nitro matched the addressed cover receiver's
one-byte copy to the dispatcher insertion on socket inode 6574897.
Readiness was 1 and the private Qwen answer replayed successfully.
The genuine run matched the copy on inode 6651105 and reported readiness
0. Both runs are optional evidence for individual receives.
[Cover replay](receipt-queue-cover-fixture/replay.json) · [Genuine replay](receipt-queue-genuine-fixture/replay.json)

A non-debug Nitro run exercised the pidfd check with the pinned genuine
client. Enrollment and receipt independently reported inode 3393516, the
notification carried bit 0, and strict process-identity replay succeeded.
A local socket test also accepted an enrolled child's queued datagram after
the parent reaped it. A separate test supplied a matching numeric PID with
a different real pidfs key and observed rejection before signaling.
[Pidfd capture](pidfd-receipt-genuine-fixture/replay.json) · [Process identity tests](test_dispatch_receipt.py)

An earlier non-debug Nitro run with the pinned genuine client recorded PID
11 for both the enrolled client and the received zero-bit notification.
The receiver sampled its clock 1,520,048 ns after the public dispatch
target. Replaying the capture with an altered PID or with the credential
removed failed the sender-evidence check.
A separate non-debug run exercised a positive cover notification with
the addressed private Qwen reference. PID 12 matched the enrolled client,
the received byte matched the local ticket, and the receiver sampled its
clock 1,508,045 ns after the target. The runs used different public cutoff
budgets to exercise both bit values.
[Genuine capture](credentialed-genuine-fixture/replay.json) · [Addressed cover capture](credentialed-cover-fixture/replay.json)

Earlier host-visible timestamps, including any observation of the raw
datagram before the receiver samples its clock, keep their original
proof obligations.
The non-debug captures identify the intended field and exercise its
projection; they do not establish a deployment refinement bound.
Use `replay_session.py --disclose-notification-receipt-time` with an
enrolled dispatcher capture to view the additional permitted release.
[Replay](replay_session.py)

Replay of four archived Nitro captures exercises a positive notification
on both arms, a zero-bit notification, and a stopped run with no receipt.
The first three emit one timestamp each. The last emits none. In the
prebuffered pair the write ran 398.810–399.336 ms after receipt on
genuine and 399.385–399.966 ms after receipt on cover. These times
remain in the host view. One pair gives no conditional probability
bound. [Replayed disclosures and remaining observables](notification-receipt-time-replay.json)

The prebuffered captures also constrain how many addressed payload bytes
had returned at the same elapsed time after each receiver's clock sample.
At **401 ms** the cover reader had returned all eight bytes. The genuine
reader could have returned at most one. This follows even allowing the
kernel return to occur anywhere between the collector's samples bracketing
each read. For these two recordings the returned byte counts must differ
throughout `[400235907,401916156)` ns and can differ only within
`[399361093,401954456)` ns after receipt.

The comparison now reports these windows with
`--disclose-notification-receipt-time` when both arms have qualified
receipts and checked read records. At each delay it sums the actual byte
widths of reads definitely completed and of reads possibly completed.
This removes the equal-chunk-size premise for comparing the two byte
counts. It gives no credit for equality of byte contents, individual return
timestamps, EOF or earlier history. The computation compares the archived
executions on their own receipt clocks. A distributional claim still needs
the original execution laws and the genuine online receipt source.
[Checked archive example](test_dispatcher_reads.py) · [Verified count bounds](receipt_time_profile.rs)

Serial reads make this comparison sharper. At a fixed tick at most one
read on each arm can be in progress. Its entire chunk returns together,
so only the byte counts immediately before and after that read are
possible. For example, a four-byte read in progress can give a count
of zero or four. A reader that has already returned exactly two bytes
differs in either case, even though two lies inside the numerical interval
from zero to four. [Indivisible return proof](receipt_time_profile.rs)

The replay also compares the **sequence of returned chunk widths, including
EOF**, at each receipt-relative delay. Once two completed chunk widths
differ, later reads cannot make the sequences equal. In the prebuffered
pair, both readers returned eight payload bytes in the same three chunks.
The cover reader's EOF had returned by 900.162239 ms after its receipt.
The genuine reader's EOF read began at 901.006391 ms after its receipt.
Throughout that half-open interval, the payload counts agree and the
completed read histories differ. These are bounds from two checked
recordings, with each actual return allowed anywhere in its own syscall
bracket. Equal widths and EOF status alone do not certify matching bytes
or timestamps. [Paired replay](dispatcher-cover-prebuffered-fixture/comparison.json)

A constant timing correction cannot align all four returns in this pair.
Measured relative to each arm's receipt, the second read's genuine-minus-cover
delay is at least 1,575,832 ns. The EOF return's delay is at most 1,523,361 ns.
The two requirements are separated by 52,471 ns. Even granting one arbitrary
integer-nanosecond shift and choosing the most favorable return instant in
every recorded bracket, at least one return differs by **26,236 ns**.
The optimum shifts are 1,549,596 and 1,549,597 ns added to cover time.
With the original receipt anchors, the smallest achievable maximum difference
is **1,575,832 ns**.

For each corresponding read, including EOF, replay subtracts the cover
return bracket from the genuine bracket. Let `L` be the greatest lower
endpoint and `H` the least upper endpoint of the resulting intervals.
One shift fits every return exactly iff `L <= H`. Otherwise the least
maximum residual is `ceil((L-H)/2)` in integer nanoseconds. The row-wise
choices are jointly feasible within these timing constraints because the
checked syscall brackets are serial in each arm. Replay compares schedules
only when both recorded width sequences agree. The fit diagnoses this
archived pair. Exact clock observations remain in scope, and the proof
grants the simulator no shift or timing tolerance.
[Interval proof](receipt_time_profile.rs) · [Replayed fit](dispatcher-cover-prebuffered-fixture/comparison.json)

#### Local EOF after a protected handoff

A recipient that holds a complete immutable answer can derive EOF from
its own read cursor. The receipt-time profile now has a verified variant
that starts waiting, accepts a record addressed to this recipient through
the existing handoff, and installs the bytes only if protected decoding
succeeds. Each subsequent read takes at most the requested bytes from
the unread suffix. A positive read on an exhausted or initially empty
answer returns EOF, including on repeated reads. A zero-byte demand
returns an empty fragment and consumes nothing. A recipient close drops
the suffix. Missing or rejected handoffs leave a waiting reader without
an answer. [Executable slice reader](sealed_reader.rs)

Under the isolated profile's existing driver and online receipt contracts,
the real and ideal executions with this reader have identical complete
histories through every finite adaptive stop. The decoder and reader
operate on the private recipient side. Only the addressed recipient gets
its fragments and EOF. No independent writer-retirement event is needed
to determine the result of an authorized read once the body is installed.
The compiled check reads the output of the pinned decoder through this
interface, including zero demands and repeated EOF.
[Stopped application theorem](receipt_time_profile.rs)

The bounded Qwen specialization fixes both the evaluator and the recipient
decoder. Starting from an empty epoch and a waiting reader, it proves
equality of stopped histories with the pinned two-token record semantics.
The executable handoff accepts a byte slice, checks the 16-byte wire width,
runs the existing V3 reply parser and tokenizer, and exposes exactly the
decoded prefix of the recipient's private scratch buffer. A canonical
end-of-sequence record decodes to an installed empty answer, so a positive
read gets addressed EOF. A malformed record, a tokenizer rejection, or a
missing matching address leaves the waiting reader without a reply. The
first-read theorem also preserves the underlying public observation in
all these cases. [Qwen epoch and first-read theorems](receipt_time_profile.rs)
· [Concrete decoder and reader](sealed_reader.rs)

For a genuine transport read, the first private reply can now be derived
from the ciphertext opened under the enrolled receive key. The checked
composition calls the authenticated reader and projects its return through
the addressed handoff and Qwen decoder. A grant for the matching recipient,
registration strictly before the cutoff, and reaching the cutoff are all
required. Fewer than 50 response bytes consumed or fewer than 36 local
receipt bytes written leave the reader waiting. For a qualifying record
that renders successfully, the theorem determines the first fragment or
EOF and the exact unread suffix for every read capacity. Enrollment,
the grant and the cutoff facts are inputs to this theorem. It covers a
completed read call on the genuine path. A deployment still has to realize
the modeled handoff and account for stops during that call.
[Authenticated transport to first private read](read_authenticated_body.rs)

This changes the recipient interface. In the prebuffered Linux captures
the first three reads drained the answer and the next pre-wait byte count
was zero on both arms. The pipe could still be open and its collector
polled for hangup before returning EOF. A deployment using the protected
reader must establish the complete addressed handoff, keep its buffer
and cursor private, and account for observable scheduling, read return
times, resource effects and any remaining raw descriptors. A caller can
still delay its next read. The two archived Linux runs exercise the pipe
profile. [Archived comparison](dispatcher-cover-prebuffered-fixture/comparison.json)

## Platform and application contract

1. **Protected computation and recipient.** The protected executor owns the
   prompt, decoder, status and genuine addressed result. Its record semantics
   are those of the pinned bounded application, with its existing numerical,
   encoding and storage assumptions. In the theorem, `eval(input,k)` is the
   authenticated recipient's result, including any permitted private status,
   for private execution seed k. Specialize it to the pinned tokenizer,
   Qwen weights, two-token decoder and private result opening. Padded wire
   encodings and partial private construction stay inside the component.
   The abstract theorem assumes functional correctness of that specialization.
   Relaxation 6 below verifies the bounded native specialization. The
   theorem holds for every such evaluator. An epoch binds its address before
   the initial state. Overlength admissions produce no active request.
   [Native bounded generation](README.md#bounded-generation-through-the-fixed-reply)
2. **Public I/O machine.** One public machine processes host actions using
   only its prior public state, its previous latch disclosure and public-path
   randomness. It supplies all host observables, including exact times,
   faults, public transfer prefixes, queue operations visible outside the
   boundary, resource events and stop opportunities. Its operations include
   admission, receipt opportunity, cutoff, receive and retirement. Idle
   steps can expose intervening observations. For the checkpoint profile
   configure the opportunities from the public schedule. The theorem also
   permits arbitrary host delays, duplicates and early retirement. Source
   the simulator's public coins from the same public process independently
   of private coins and inputs, with any public temporal correlation carried
   in the machine state or its tape. Protected writes, execution progress,
   internal queue times and cleanup have no other path to host observations,
   including through contention or delay of the public machine. This strong
   physical isolation assumption is essential.
3. **Authenticated confidential transport.** Use an ideal authenticated
   channel with public framing and private addressed delivery. Any visible
   public-channel tokens are generated by the public machine. Private
   recipient delivery is atomic at a successful receive. A caller can act
   on that delivery in its very next environment decision. An instantiation
   with actual ciphertexts, attestation and observable partial private
   writes needs a separate channel refinement for this entire interface.
4. **Private progress and cutoff.** A trusted local receipt completion is
   accepted on a receipt opportunity for the active epoch. Completion of
   protected work and the local receipt can depend on private state, input
   and the private tape. At the first live cutoff the component discloses
   exactly whether a completed addressed record and receipt are both present.
   Ready failures or rejections may carry a private status. The first receive
   consumes the opportunity, including a receive before cutoff. A positive
   latch delivers the genuine record to the enrolled address. A negative
   latch, retirement, or premature receive makes a later answer unavailable.
   There is no availability or fairness assumption.

## Simulator and proof

The real machine retains its worker record and a Boolean latch. The ideal
functionality keeps an addressed deliverable only on a positive cutoff.
The simulator runs the public I/O driver and remembers the disclosed bit
and whether receive or retirement has closed the opportunity. It proposes
each public operation before the functionality supplies that step's
disclosure. On receive it can reproduce the notification from its own
state. Only the functionality sends the private answer. This construction
fixes one simulator for all prompts, private results and adaptive hosts.

Start with an empty worker, no latch and an unconsumed opportunity.
The state relation identifies the public driver state and the open worker.
The ideal deliverable equals the real record exactly while a positive
latch is pending. For every command and pair of tape elements the Verus
proof checks that the step preserves the relation and produces equal public
and addressed private replies. Induction on the finite tape gives identical
histories even when the environment chooses its next command or stops after
seeing a private reply. Coupling identical copies of each arm's public and
private tapes gives the correct marginals under the contract. Pointwise
equality then gives identical acceptance probabilities for every test. The
proof uses no measured latency threshold, guessed prompt or assumed
full-history overlap.

The separate epoch lemma checks the ordinary success trace, a missing
receipt, unfinished work, and a repeated receive. It checks the returned
private value against the evaluator and the enrolled address. The proof
driver includes negative controls that falsify the reported bit and drop
the private delivery. Run `check_addressed_delivery.py --exports EXPORTS
--transport-boundary` in the existing proof environment.
[Verus machines and proofs](isolated_application.rs) ·
[Proof driver](check_addressed_delivery.py)

## Scope of the number

Zero is the full application advantage **in this isolated, ideal-channel
profile**. If a concrete implementation is shown to refine the real side
with full-view distinguishing error at most δ, its advantage against the
same ideal side is at most δ by the triangle inequality. If platform and
channel refinements are separate hybrids with errors δp and δc, this gives
min(1, δp + δc). Each refinement must preserve the exact adaptive interface
above. Current Nitro evidence authenticates the service image and exercises
genuine and cover replies. It supplies neither concrete refinement bound.
[Measured deployment status](../../assurance/security-experiment-v3.md)

## Relaxation 1. Incremental private delivery

The recipient may now receive the authorized result over multiple reads.
At release, the channel takes custody of the complete authenticated record
for the enrolled address. Each environment step can privately request up
to n bytes, wait by requesting zero, or close. A read returns the next
available prefix. Closing discards the unread suffix and precludes later
delivery. The environment can stop, send a public signal, or choose the
next read size after seeing any prefix. Once handed off, the record is in
recipient custody, so retirement of the producer does not revoke it.

On the real side the reader has the original record and an offset. On the
ideal side the private mailbox holds its unread suffix. Verus proves that
each read gives the same private reply and preserves this relation. Induction
over the joint game gives identical stopped histories, including the exact
public timestamps and every addressed fragment. The existing public simulator
receives neither the offset nor the fragment. The split-record lemma separately
checks that two reads concatenate to the authorized answer, and that closing
after the first read suppresses the remainder.

**Advantage is 0 under the other isolated-profile assumptions.** The complete
record is authenticated before its first byte is exposed. Private read sizes,
returned counts, EOF information and delays must stay within the recipient
boundary except for authorized signals or behavior already reproducible by
the public machine. A host-visible pipe whose read count depends on the
private answer still needs a separate refinement. This theorem models a
private read interface with no explicit EOF message. A positive read on an
empty authorized record yields one empty record fragment; a read with no
pending record yields no private reply. [Streaming theorem](isolated_stream.rs)

The `zero_advantage` theorem starts each trial with an empty worker, an
unset latch and an empty reader. It allows any finite weighted distribution
of trials with positive total weight. A trial fixes the adaptive environment,
host, final test, initial public machine and finite tape. The same simulator
is used across trials. For each trial the incremental-read theorem gives
the same stopped history, so the test casts the same vote. Summing with
the trial weights and dividing by their total gives exactly zero difference
in acceptance probabilities. The weights represent the profile's coin law;
a deployment still has to justify that law for its public and private
interfaces. [Probability theorem](isolated_stream.rs)

## Relaxation 2. Public transfer counts for the padded response

The host now sees the requested and returned byte counts for each read of
one 16-byte application response body. It may choose its next action or
stop after seeing either a short read or a zero return. A step with no
read is distinguishable from a read returning zero. The authorized
recipient can still read the decoded answer incrementally and choose
its next private read size after seeing a prefix.

At one public offer, the real transport takes custody of a fixed-width
body whose contents can depend on private state and randomness. The
simulator initializes a counter to the public response width. For a read
of r bytes with a public-path allowance g, the real transport takes a
prefix from the eligible bytes. The simulator returns the smaller of r,
g and the number remaining, then subtracts the returned count. The
Verus invariant equates its counter to the length of the actual unread
body after every action. A duplicate offer cannot refill a body.
Closing discards any remainder. A receipt opportunity requires an
exhausted body and the existing local receipt-completion rule.

For example, a request for five bytes can stall with zero returned and
then return three on a retry. A subsequent request for twenty can return
the remaining thirteen. Verus checks these counts, the receipt gate and
the zero return on a further read. The public-count theorem composes the
byte-buffer refinement with the private-read theorem and checks equality
of test acceptance probabilities under each admissible finite weighted
trial law. **Conditional distinguishing advantage remains 0.**
[Count and application theorems](isolated_counts.rs) ·
[Response width and encoder](../../src/v3_wire.rs)

The public offer, service allowance, errors and exact observation times
must be reproducible from public machine state, host actions, prior
authorized disclosure and public-path coins. The allowance can vary
across reads and need not itself be disclosed. The transport cannot
truncate this body at the end of the decoded answer. Payload contents,
private read counts and producer progress remain protected. The 16 bytes
count the application body; the deployed channel's ciphertext framing,
kernel return behavior and timing still need their own refinement.

## Relaxation 3. A bounded private influence on public reads

**Claim.** If the cumulative conditional probability budget for read
discrepancies is ε on every still-matched path, the full stopped
application distinguishing advantage is at most ε. The public simulator
is the fixed 16-byte counter from relaxation 2. It receives no private
grant, discrepancy flag or budget. The recipient retains incremental
private reads and the host can adapt after seeing each public count.

**What can differ.** At a read, the real transport can use private state,
input and execution randomness to change both the service allowance and
the next state of the public driver. The observer sees the requested and
returned counts. The proof compares those counts, the projected remaining
body state (waiting, remaining byte count or closed), and the driver's
next state. Two different allowances that both exhaust the same final
three bytes cost nothing if the next states agree. Conversely, two reads
that both return three bytes can incur a discrepancy if they leave
different scheduling or queue state. Subsequent observations on that
branch can then differ arbitrarily.

**Certificate.** For each allowed adaptive environment, host and test,
use a finite joint tree of random choices with the correct real and
ideal marginals, including tape termination and the profile's public and
private coin laws. Each arm executes its own commands against its own
history. The common-index construction uses shared protected execution
and public driver seeds as in relaxation 2; the privately adjusted
allowance is generated on the real side. Marginal validity for a proposed
deployment is a premise. At each reached matched prefix, choose a fee
before the next draw. The conditional mass of children with a transport
discrepancy must be at most that fee. Subtract the fee on *every* surviving
child, including a stalled read; no path can spend more than its initial
budget ε. Stops spend nothing further. The certificate is for analysis
only and requires no independent-read assumption.

**Proof.** On a good child the byte-buffer refinement preserves the
complete public and private replies and the relation between successor
states. Hence both observers make the same next decision. On a bad
child the conditional acceptance probabilities can differ by at most
one. If the remaining budget at a prefix is B and its fee is f, the
weighted contribution from bad children is at most f; surviving children
contribute at most B − f in total. Induction up the tree bounds the
absolute difference at the initial epoch by ε, for every finite horizon.
A uniform certificate over allowed inputs, strategies and horizons gives
the application bound. [Checked transport and application theorem](read_risk.rs)

For example, at most ten read attempts with conditional discrepancy at
most 0.0001 per attempt give ε = 0.001. For arbitrarily many retries a
sufficient alternative is a conditional allowance of ε/2 on the first
attempt, ε/4 on the second, and so on. These examples specify assumptions;
neither rate has been measured on Nitro. The exact clock and other current
observations are still generated by the common public path while the
states match. Authenticated delivery, protected evaluation and the public
offer rule retain their earlier assumptions.

## Relaxation 4. Exact read-return timing

The host sees the exact return tick on each public transport read, including
reads that return zero bytes. The simulator uses its public driver's tick.
On a read, the real transport can jointly change the return tick, allowance
and successor driver state using private state, input and randomness. The
proof charges the conditional probability that **any** of the exact tick,
effective count or successor driver state differs. One draw that changes
all three spends its probability mass once. Returning the public tick on
every draw recovers relaxation 3.

The same stopped application theorem bounds the advantage of every adaptive
test by ε under the joint certificate from relaxation 3. A test can branch
on a one-tick difference. In the checked two-outcome example, the simulator returns at tick t. The
real transport returns at t + 1 with probability q and at t otherwise.
With counts and successor state fixed, the discrepancy has mass exactly q.
A host testing for a tick later than t can distinguish those two laws
with advantage q on that read. [Read timing and application proofs](read_risk.rs)

For a deployment, the certificate must cover the joint outcomes under both
execution laws at every relevant matched history, including retries. Other
host-visible clock samples, events before a read returns, scheduling and
failure observations still require the common public path or their own
justification. The model supplies no measured deployment value for ε.

## Relaxation 5. Charge the first difference in the observed history

The application bound also holds with ε equal to the probability that the
two executions produce any unequal round before stopping. Compute this on
a joint tree with the correct real and ideal marginals. A stop on a matched
history contributes zero. At a live node, take the probability-weighted
average over children. An unequal round contributes one. An equal round
contributes the remaining risk from the two actual successor states.
The comparison includes the entire public record with exact ticks and the
addressed private replies available to the environment. The host still
receives only the public projection.

This removes the pathwise fee certificate, the requirement to match hidden
successor states, and the requirement to generate both executions from
identical driver coins. The simulator reads only its own coordinate of the
tape. A rare retry can carry conditional risk one. In the checked example,
the real execution privately sets a flag with probability q. A later round
exposes that flag. Both the first-difference probability and the advantage
of testing the second round are exactly q. With q = 0.001, a pathwise fee
covering the rare retry would need 1, while the application bound is 0.001.
[Stopped observation theorem and retry example](read_risk.rs)

The theorem accepts a real machine with arbitrary hidden state and the V3
ideal simulator. It permits private influence on any modeled event.
Applying it to Nitro requires a faithful real machine, a complete observer
interface and a bound on mismatch mass under the original execution laws.
A finite-horizon calculation covers that horizon and strategy. The
worst-case application claim needs a uniform bound over allowed strategies,
inputs and horizons. This proof extends the finite paired-tape
[first-difference argument](../ideal-attestation/joint_environment.rs)
to the weighted branching model used for the read budget.

## Relaxation 6. Derive the private evaluator from bounded Qwen generation

For a UTF-8 user string of at most 64 bytes, the fixed-round service and the
ordinary two-token reference each return the same canonical padded record
when the model weights and cancellation outcome agree. Each path prepares
its own request. Valid requests for the same input contain the same model
token prefix, which fixes all four response words. The proof wrappers call
the source generation routines and establish this property on their return
values. For longer strings, the client returns a preparation error.
[Native entry points and evaluator](isolated_qwen.rs)

The application stores this padded record privately through the cutoff.
After a positive addressed handoff, it runs the client parser and tokenizer
specification before exposing incremental private reads. A failure can
therefore be ready at cutoff and produce no decoded answer. A successful
empty answer yields an empty record on a positive-sized private read.
Even with different cancellation outcomes, two genuine records at the same
handoff differ in rendered text exactly when the uncancelled result decodes
successfully. Other observations, including exact timing and the release
bit, can still differ.

The decoded application inherits both the conditional read budget and the
bound on first unequal rounds. The latter permits separately distributed
cancellation outcomes. Both statements quantify over weights. Applying
them to the pinned deployment requires the loaded decoder to contain those
weights, valid decoder and workspace initialization, the native arithmetic
contract and execution of the modeled interface. The proof driver executes
the four tokenizer table checks on its compiled inference export. These
source proofs do not supply probabilities for scheduling, I/O or failures
on Nitro. [Proof driver](check_addressed_delivery.py)

## Relaxation 7. Derive decoder readiness from the checkpoint and workspace

The evaluator now has an executable proof entry point that starts from a
borrowed BF16 byte slice, a cache and a logits buffer. Both generation
paths call the same decoder constructor as the worker. The proof derives
decoder validity, the 263-position limit, and the precise FP32
interpretation of the input bytes. It covers arbitrary initial cache and
logit contents. [Application entry points](isolated_qwen.rs)

For these already allocated buffers, setup succeeds exactly when the
checkpoint has 1,192,099,840 bytes, the cache has 15,081,472 u32 words,
the logits have 151,936 f32 entries and the planner budget is at least
60,325,896 bytes. That budget covers the cache and two output words.
Weights, logits, stack and tokenizer memory require additional storage.
A setup failure is separate from a prompt preparation error or a completed
padded record. The constructor proof covers short and oversized caches,
bad checkpoint lengths and invalid capacities. [Decoder](../../src/decoder.rs) ·
[Layered cache](../../src/layered_cache.rs)

For the authenticated-loader path, the decoder borrows the immutable buffer
that passed the configured digest and EOF checks. The resulting record is
the evaluator's record for exactly the bytes read by the loader. Fix a
reference checkpoint with the configured digest before loading. If the
returned record differs from the reference evaluator at the same input and
cancellation outcome, the proof identifies two distinct byte strings with
that digest. This uses the loader's hash contract and requires no assumption
that the digest function is injective. The application bounds in relaxation 6
can therefore use the BF16 interpretation of the authenticated bytes directly.
[Authenticated loader](../../tee/boundary/src/artifact_loader.rs)

The local image's SHA-256 matched the published packed Qwen digest. A
byte-for-byte comparison also matched the image to the local private
reference's checkpoint. A deployed run still needs evidence tying
its image or its authenticated loader to that digest. The independent Linux
worker reads its model file directly. Allocation, OS failures, startup timing
and the host's view of those events remain part of the deployment proof.
[Release evidence](../../assurance/RELEASE-EVIDENCE.md) ·
[Linux worker](../../examples/v3_mailbox_worker.rs)

## Relaxation 8. Bind the Linux mailbox worker to the verified checkpoint

The genuine shadow supervisor and cover supervisor copy exactly
1,192,099,840 bytes into a Linux memfd, check for EOF, seal the memfd
against writes, growth, shrinking and further seal changes, then hash its
contents against the enrolled SHA-256. They pass that descriptor through
exec. The worker opens its own descriptor via procfs and constructs its
decoder from those bytes. Replacing the original path or changing the
source file after verification cannot change the selected bytes. Both
supervisors perform this operation before the worker announces readiness.
[Shared launcher](mailbox_placement.py)

For a fixed resident image, Verus transfers the first-difference bound for
the entire stopped application test to the selected checkpoint. If both
images have the enrolled digest, any violation of that bound exhibits
distinct resident and selected byte strings with the same digest. This
uses the previously verified BF16 interpretation. Applying it to the
native launcher relies on Linux seal, descriptor inheritance and procfs
semantics, correct hashing, and execution of the enrolled worker.
[Selected-image theorem](isolated_qwen.rs)

The Linux replay checks the inherited descriptor after source replacement,
attempts a write and two resizes, and exercises rejected sizes and digests.
In a native grant replay the worker returned `Прив` for `Привет!`. An
affinity-pinned stop replay checked the digest and seals through the live
worker descriptor. A genuine shadow supervisor also announced readiness
and retired its worker on the public command. The sealed snapshot adds one checkpoint-sized memory
object retained through worker exit, plus copying and hashing before ready.
Allocation, timing, failures and retirement remain observable where the
deployment exposes them. Earlier captures describe the earlier launch path.
[Replay and negative controls](check_mailbox_worker.py)

## Relaxation 9. Include unequal startup and failed reservations

The application comparison can begin before the worker becomes ready.
For each complete observed startup history h, let p(h) and q(h) be its
probabilities in the real and selected-checkpoint experiments. Include
errors, exact timestamps, host actions and addressed private replies seen
by the environment. A host that stopped during setup contributes its
stopped history. On a common history, run the same adaptive strategy from
that prefix with each arm's own successor state. Let e(h) bound the
probability of a subsequent first difference on that conditional law.

The full distinguishing advantage is at most

    1 − Σ_h min(p(h), q(h)) · (1 − e(h)).

This accounts for unequal startup probabilities and charges continuation
risk only on common startup mass. A terminal failure with the same
complete history in both arms has e(h) = 0. If precisely one execution
can produce another observation, the theorem allows e(h) = 1. If the
environment has already stopped, there is no remaining charge. The public
and private observations after readiness use the bounded Qwen application
interface from relaxation 6. [Application theorem](isolated_qwen.rs)

For example, suppose the only two setup histories are ready and failed.
Let readiness have probability 0.99 in the real execution and 0.98 in
the ideal execution. With conditional risk 0.001 after ready and zero
after a common failure, the bound is **0.01098**. A test attains this bound if it accepts
all ready real executions and 0.999 of ready ideal executions, and
rejects failures. If both arms instead always
fail with the same history, the bound is zero even though availability
is zero. [Weighted proof and sharp two-outcome example](read_risk.rs)

The theorem takes separate normalized finite setup distributions. It needs
no coupling of setup execution tapes or independence between startup and
later work. Continuation trees must have the correct conditional marginals.
A startup bin can be refined to encode a mixture of hidden starting states.
Only corresponding parts with identical observed histories can share mass.
Distinct visible errors or ticks must remain distinguishable. For a
randomized strategy include its known coins in the view or condition on
them before averaging.

A partial certificate needs only lower bounds on common startup mass and
upper bounds on continuation risk where the claimed common mass is positive.
All other bins may contribute zero. In the example, certifying just the
ready bin gives 1 − 0.98 × 0.999 = **0.02098**. Certifying the common
terminal failure mass of 0.01 improves it to **0.01098**. Neither number
is a deployment measurement. For a deployment guarantee, the certificate
must cover the claimed strategies, inputs and horizons under the original
execution laws.

## Relaxation 10. Bind the worker executable at launch

Both mailbox supervisors now execute a sealed copy of the enrolled worker.
File size selects a candidate from the builds allowed for the epoch. The
supervisor copies exactly that many bytes, checks for EOF, seals the copy
and verifies its SHA-256 against the candidate's pin. It passes the executable and model descriptors to a
single-threaded bootstrap on the trusted client. The bootstrap reuses
the supervisor's interpreter through procfs, applies the configured CPU
affinity, and executes the code descriptor directly. Replacing the source pathname after either
digest check cannot switch the worker or its weights. The base and
fixed-stack builds keep their separate pins and eligibility rules.
[Mailbox launcher](mailbox_placement.py)

The worker receives the same two arguments in both roles. The model is
available at descriptor 4. The executable descriptor closes at exec, and
the worker uses descriptor 3 for its own duplicate of the mailbox socket.
The active-process collector hashes the running executable through procfs.
Native checks read the seals and digests from the ready process and reject
a same-size substitution before launch. [Native checks](check_mailbox_worker.py)

Starting at any observed prefix, Verus transfers the continuation bound
for the selected code and checkpoint to the resident pair. A violation
requires a live real continuation and distinct bytes with the same
verified digest for at least one artifact. This removes the need to assume
that the source executable stays at its pathname through exec. Applying
the theorem requires a faithful execution model for the enrolled code,
a trusted supervisor and bootstrap, and Linux descriptor and seal semantics.
The kernel must permit the sealed executable to run for startup to succeed.
The copy, extra bootstrap, observed process identity, startup failures and
exact timing remain in the startup distributions from relaxation 9.
[Continuation theorem](isolated_qwen.rs)

## Relaxation 11. Fix the native worker environment at exec

Previously the bootstrap forwarded the supervisor's environment to the
worker. Even with identical binaries, arguments and weights, a role flag
or a different environment length could then affect the initial worker
stack. Both supervisors now pass only the optional public CPU assignment
to the bootstrap, formatted as a decimal integer. After applying affinity,
the bootstrap supplies an empty environment to the native exec. The native
check reads the ready worker's initial environment from procfs and requires
zero bytes. [Launcher](mailbox_placement.py) and [native check](check_mailbox_worker.py)

To apply `enrolled_worker_bound`, specialize its execution function to
the Linux native exec with an empty environment in both instances. This
argument is fixed for every successful launch, independently of the parent
environment. Other execution state, including affinity, inherited kernel
resources and address randomization, still belongs in the execution law.
All pre-exec observations, failures, and timestamps still belong in the
startup distributions of `startup_bound`. This change alone supplies no
numerical lower bound on their overlap.

## Relaxation 12. Fix the kernel-recorded worker executable name

Linux x86-64 records an executable name on the initial stack and points to
it through the auxiliary vector entry `AT_EXECFN`. With the previous
launcher, native checks found `/dev/fd/7` and `/dev/fd/5` under different
parent descriptor layouts, even with the common worker argument list.
Both roles now execute descriptor 5. The ready-worker check reads the
auxiliary vector and verifies the complete NUL-terminated name
`/dev/fd/5`. [Launcher](mailbox_placement.py) and [native check](check_mailbox_worker.py)

The bootstrap first duplicates the sealed code into a free slot at or
above 6, installs the sealed model at 4, then copies the saved code to 5
with close-on-exec. For every incoming layout, `worker_exec_handoff`
proves that these successful descriptor operations put the original images
in the slots used by `enrolled_worker_bound`, including when the model
overwrites the incoming code slot. A failed duplication belongs to the
startup law. The kernel-recorded name is fixed on the checked exec path.
Its address, other auxiliary vector entries, and observable launch times
still depend on the platform execution law. [Descriptor proof](isolated_qwen.rs)

## Relaxation 13. Remove the worker's inherited output channels

The genuine shadow supervisor publishes readiness on its own stdout pipe.
Previously its worker inherited a writer to that pipe and both roles
inherited their supervisors' stderr. The native worker prints a diagnostic
when startup fails. A worker could therefore affect a supervisor stream by
writing bytes or by keeping its writer open until retirement.

The shared launcher now opens the Linux null device for writing and checks
the opened descriptor's character-device type and device number (1, 3).
It connects both bootstrap output descriptors to that verified handle before
starting the interpreter. Worker startup and record delivery use the private
datagram socket on stdin. The supervisor still publishes its own readiness
and reports its own failures. Worker diagnostics are discarded.
[Launcher](mailbox_placement.py) and [worker protocol](../../examples/v3_mailbox_worker.rs)

Under Linux descriptor and null-device semantics, worker writes to stdout
or stderr deliver zero bytes to the supervisor streams, and these slots
hold no reference to either supervisor writer. The image handoff lemma
preserves the mailbox and both output slots through the bootstrap's remap.
The native check inspects both output devices on the ready process.
[Descriptor proof](isolated_qwen.rs) and [native check](check_mailbox_worker.py)

A zero locked-memory limit exercised a startup error locally. The direct
worker emitted 37 diagnostic bytes. Through the launcher the supervisor
streams received zero worker bytes and the worker exited with status 1.
The startup law still includes device-open failures, readiness, EOF, exit,
and exact timing. A host that observes write system calls or resource
usage retains those observations in its view.

## Relaxation 14. Validate reservation readiness against worker exit

A queued readiness datagram can outlive its sender. Both supervisors now
open a pidfd for the reserved worker before receiving the startup packet.
After receiving exactly `R` they poll that pidfd once with zero timeout.
An observed exit rejects the reservation. On success the supervisor keeps
the same pidfd through public retirement. An exit without a packet leaves
the existing 60-second receive timeout in place. A negative poll establishes only that the kernel reported no exit at
that sample. Exit during placement checks or afterwards remains part of
the execution law.
[Shared startup rule](mailbox_placement.py) and [queued-packet regression](check_mailbox_worker.py)

For an identical complete observed startup history, including any final
visible cleanup, `rejected_reservations` proves that two rejected
reservations contribute zero continuation cost in `startup_bound`.
The underlying packet contents and exit samples may differ. A rejected
reservation can be represented by a terminal state only once its visible
failure path is complete. The bound still charges unmatched startup mass,
including different diagnostics, exit observations or clock readings.
[Rejection lemma](read_risk.rs) and [application theorem](isolated_qwen.rs)

## Relaxation 15. Certify startup overlap across a group of exact histories

Choose a group G of startup bins from relaxation 9. They retain the full
observed histories, including exact ticks and stops, and any refinement
needed for the conditional successor laws. Write P and Q for the two
original startup distributions and e(i) for the conditional continuation
cost in the application theorem. Within that theorem, two aggregate
guarantees suffice.

1. For every event E contained in G, Q(E) ≥ α P(E) − δ, with 0 ≤ α ≤ 1.
2. Under P, the sum of P(i)(1 − e(i)) over G is at least U.

Then the application advantage is at most **min(1, 1 − α U + δ)**.
For α = 1, a coupling of the original complete startup laws that disagrees
with probability at most δ suffices for the first guarantee. For the
second, a lower bound on P(G) minus an upper bound on the unconditioned
sum of P(i)e(i) over G suffices. These guarantees allow startup timing
and later continuation risk to be dependent.

To see where the slack goes, consider the subset D of G where
Q(i) < α P(i). The total positive shortfall is α P(D) − Q(D), at most
δ. Covering that shortfall once leaves at least α U − δ in the retained
mass of the original application theorem. No individual timestamp
probabilities need to be supplied as certificate inputs.
[Aggregate certificate](read_risk.rs) and [application bound](isolated_qwen.rs)

For example, α = 1, δ = 0.003 and U = 0.998 give an advantage of at most
0.005. These values are illustrative. Matching the frequency of G alone
cannot justify δ. Both arms could always reach readiness with disjoint
sets of possible exact timestamps. A deployment certificate must cover
the subevents and conditional continuations for the claimed adaptive
strategies, inputs and horizons.

## Relaxation 16. Use a partial coupling of startup executions

A joint construction can supply startup evidence directly. Give each
finite witness outcome j a nonnegative weight w(j) and the startup bins
L(j) and R(j) that it reaches. For every bin, the total weight assigned
to its left side must fit within its real probability, and the total
assigned to its right side must fit within its ideal probability. A
coupling with the correct original marginals satisfies this automatically.
A partial coupling can omit outcomes whose contribution is unknown.

With the continuation costs e from relaxation 9, the application advantage
is at most

    1 − Σ_{j : L(j) = R(j)} w(j) · (1 − e(L(j))).

An equal index denotes a matched complete observed history, including
timestamps and host choices, with the stipulated conditional continuation
laws. Comparing raw RNG seeds or only the readiness bit would not establish
that match. The proof sums all uses of each marginal bin, so separate
witness outcomes can share a bin without spending its mass twice.
The bound assumes no independence between a startup mismatch and the
continuation cost. [Partial coupling proof](read_risk.rs) and
[application theorem](isolated_qwen.rs)

When the two laws are known exactly, assigning weight min(P(i), Q(i))
to the pair (i, i) for every bin recovers the full retained mass of
relaxation 9. Thus the best partial coupling recovers that bound exactly.
An incomplete witness gives a conservative upper bound.

For example, if a construction matches 0.99 of the mass on histories
with zero continuation cost, it proves a bound of 0.01 even if the other
0.01 all mismatches. A separate allowance of 0.01 for startup mismatch
and 0.01 for continuation risk on that same unmatched mass gives 0.02.
These figures illustrate how to count the overlap. Applying the result to
the deployment requires a construction valid under the original execution
laws and the claimed adaptive strategies.

## Relaxation 17. Pair distinct hidden startup states

The real and ideal experiments may now keep separate lists of startup
outcomes, including different numbers of hidden successor states. A
certificate specifies a weight for each pair it uses. All weights leaving
a real outcome must fit its original probability, and all weights entering
an ideal outcome must fit its original probability. To count a pair, the
complete observed histories on both sides must agree, including the host's
actions, exact timestamps, and any private replies visible to the environment.

The Qwen application theorem runs the continuation comparison on each
pair's actual successor states. It allows a different joint continuation
tape on each pair. For the test being bounded, each tape must reproduce
the original conditional acceptance rate of each endpoint. In particular,
splitting a startup state among several pairs requires this check on each
pair. A witness cannot select a favorable subset of future executions and
then claim the entire startup state's probability.

For pair weight w and conditional first-difference cost e, the application
bound is **1 − Σ w(1 − e)**. The sum runs over the certified pairs. For
example, two real states of probabilities 0.25 and 0.75 could both pair
with the same ideal state if their complete observed startup histories
agree. Pair costs of 0.001 and 0.003 would give a bound of 0.0025. This is
an illustrative calculation. The deployment needs evidence for the
original marginal probabilities and the continuation comparisons.
[Transport inequality](read_risk.rs) and [bounded Qwen application theorem](isolated_qwen.rs)

## Relaxation 18. Preserve continuation probabilities across a mixture

A startup state can participate in multiple pairs whose continuations have
different probabilities of passing the observer's test. For a state with
original probability p and conditional pass probability x, let each
incident pair have weight w and conditional pass probability u on that
side. The application theorem accepts the following two inequalities,
checked separately at each original state in each experiment.

    Σ w u ≤ p x
    Σ w (1 − u) ≤ p (1 − x)

Together they bound the total paired mass by p. When the pairs use all
of p, both inequalities are equalities. With partial coverage, the
remaining pass and fail probabilities can belong to unpaired executions.
The proof uses the actual two continuation rates on each pair and retains
the bound 1 − Σ w(1 − e), where e is that pair's first-difference cost.
Complete startup observations still have to match on every credited pair.

For example, consider a state of mass one where the test passes with
probability one half. Two half-weight pairs can condition on opposite
outcomes, with pass rates zero and one. Together they use exactly one
half of the passing mass and one half of the failing mass. This
certificate is admissible even though neither pair has rate one half.
If both experiments produce identical observations on each pair, the
bound is zero for this example.

These budgets refer to the original experiment for the chosen test.
A deployment guarantee must establish them, or a marginal law implying
them, for the claimed adaptive strategies and tests.
[Mixture inequality](read_risk.rs) and [bounded Qwen theorem](isolated_qwen.rs)

## Relaxation 19. Check complete histories once for all final tests

Fix the adaptive host and environment strategies and the finite horizon.
List the complete stopped observations in a common table. Each entry
includes the full history seen by the environment, including addressed
private replies, host actions recorded in the view and exact clock
observations. For each startup state and each history entry, bound the
total probability contributed by its incident pairs by the corresponding
original probability. For a state of probability p, pair weights w, and
conditional history probabilities, the check for entry h is

    Σ w · P_pair(h) ≤ p · P_original(h).

Check this on each side, using normalized conditional laws. Summing over
all entries that a final test accepts supplies the passing budget from
relaxation 18. Summing over the complement supplies the failing budget.
The same certificate therefore works for every final test on those views.

The stopped-tree lemma connects these tables to the adaptive game. Each
terminal node puts unit mass on its actual complete history, including a
stop caused by the environment, exhausted tape or horizon. Each internal
node uses the branch probabilities of its own tape and the successors
from the actual game step. The root table then gives exactly the game's
acceptance rate for any final test. A startup state that already terminated
has the singleton law on its observed history. These checks apply to the
original and paired continuations when instantiating the Qwen mixture bound.
[History budgets and stopped-tree lemma](read_risk.rs) and
[application theorem](isolated_qwen.rs)

This removes the need to supply numerical budgets separately for each
final test. Different adaptive strategies can induce different history
laws. Deployment evidence must still cover the strategies claimed by the
application guarantee and establish the underlying clock and failure laws.

## Relaxation 20. Derive table normalization from reachable branches

For each original or paired continuation, start at its actual startup
state. At an internal node that the execution can reach, the probabilities
of its branches must be nonnegative and sum to one. Recurse only through
branches with positive probability. The check ends at the horizon, at a
node with no branches, or when the adaptive environment stops. A reservation
that has already terminated contributes its singleton history.

Under these conditions the complete-history table from relaxation 19 has
nonnegative entries and total mass exactly one. The proof derives both
facts from the terminal histories and the probabilities used at each game
step. There is no additional normalization premise on such a table.
Zero-weight branches contribute zero for every final test, so their successor
tables can be omitted. [Reachable-law and table proofs](read_risk.rs)

The mixed Qwen application theorem applies the reachable-kernel check
separately to both sides of each credited pair. After the first differing
observation, each side can follow its own adaptive history. The original
whole-tree validity condition implies both reachable checks. A branch can
be omitted only when its probability in the modeled law is zero or a
preceding stop makes it unreachable. Absence from a finite capture does
not establish either condition. [Application theorem](isolated_qwen.rs)

## Relaxation 21. Compute the exact final-test advantage from both laws

Fix the adaptive host and environment strategies and the finite horizon.
When both original stopped execution trees are available, the certificate
can evaluate each tree independently. Use common labels for complete
observable histories. Let P(h) and Q(h) be the resulting probabilities,
including exact clock observations, private replies visible to the
environment, and stops. The largest absolute gap over final tests is

    1 − Σ_h min(P(h), Q(h)).

The attaining test accepts a history exactly when its real probability
exceeds its ideal probability. The proof runs that test on the
original trees with the same host and environment decisions. The trees
may have different coin types, branch counts, and transition probabilities.
The result uses the reachable branch conditions from relaxation 20.

With random startup states, first weight each state's conditional
complete-history distribution by its original startup probability and sum
within each experiment. The same formula and maximizing test apply to the
two resulting distributions. A startup failure contributes its complete
terminal history. Hidden state labels do not enter the test. For example,
if two exact observed histories have probabilities (0.51, 0.49) and
(0.49, 0.51), the exact advantage is 0.02, attained by accepting the first
history. These numbers are illustrative.
[Stopped-tree and startup-mixture theorems](read_risk.rs) and
[selected-checkpoint Qwen theorem](isolated_qwen.rs)

This calculation removes the obligation to construct a coupling when the
full original laws are known. Partial coupling remains available when only
some matched executions can be certified. A deployment bound still needs
the original observation laws or sound bounds on them, uniformly over the
strategies in scope. Raw sample frequencies alone cannot supply them.

## Relaxation 22. Bound advantage from intervals on history probabilities

For a fixed adaptive strategy and horizon, suppose each experiment supplies
simultaneously valid lower and upper probabilities for each complete
observable history. The intervals in each arm must admit at least one law
of total mass one. The certificate can use these intervals without choosing
point estimates.

For a proposed accepting set E, add the interval endpoints inside E and
inside its complement. The largest possible real acceptance probability
is the smaller of the real upper sum inside E and one minus the real lower
sum outside E. The smallest possible ideal acceptance probability is the
larger of the ideal lower sum inside E and one minus the ideal upper sum
outside E. Maximize their difference over E. Taking all sets includes
the complementary test and thus covers both signs of the advantage.

This is the sharp bound given the intervals alone. The proof constructs
a pair of normalized laws attaining the difference for each E. It starts
at the lower probabilities, fills available real capacity inside E first,
and fills ideal capacity outside E first. Additional deployment constraints
can exclude those attaining laws. If both arms share an upper envelope H,
a simpler bound is the sum of H over all histories minus one, capped at one.
[Interval and attainability proofs](read_risk.rs) and [Qwen bound](isolated_qwen.rs)

For example, suppose there are exactly three complete histories and each
has probability at most 2/5 in either arm. The sharp bound is **1/5**.
The laws (2/5, 2/5, 1/5) and (1/5, 2/5, 2/5) attain it. This example
requires exhaustive support. Grouping many exact timestamps into three
ranges does not establish the premise.

Run `python3 proof/v3-oblivious-inference/prefix_distance.py --intervals FILE`
to calculate the bound on small supports. Supply a JSON list with one row
per distinct complete history. Each row contains `rounds` in the existing
stopped-history format and `left` and `right` pairs of inclusive bounds,
such as `[0, "2/5"]`. The calculator uses exact fractions and returns the
accepting row indices and two attaining laws in input order. The search can
take exponential time in the number of rows. Input intervals must cover
the original laws, including stops and failures. Unlisted histories are
treated as impossible. [Calculator](prefix_distance.py)

## Relaxation 23. Allow unlisted complete histories

A certificate may name only some exact histories. Give simultaneous
probability bounds for those histories and, optionally, bounds on the
total remaining mass in each experiment. The verifier places the remaining
real mass on a real-only outcome and the remaining ideal mass on an
ideal-only outcome for the bound calculation. This charges every unlisted
outcome conservatively, even when it contains a previously unseen timestamp,
failure or stop. The two artificial outcomes are accounting devices for the
certificate. The actual host sees only the original complete history.

Splitting the remaining mass this way preserves normalization and preserves
exactly the overlap on the named histories. Actual overlap on the unlisted
histories can only reduce the advantage. Applying relaxation 22 to the two
augmented laws gives a sound upper bound for the original finite execution
trees. The bound is sharp given the intervals alone when the unlisted
supports are unrestricted and may be disjoint. Knowledge that both arms
must produce the same unlisted outcome can tighten it.
[Separate-tail proof](read_risk.rs) and [Qwen bound](isolated_qwen.rs)

For example, a certified lower probability of 49/50 in each experiment
for one identical complete history gives an advantage of at most **1/50**,
whatever happens elsewhere. This premise is stronger than a 98% readiness
rate because it includes the exact observations leading to and following
readiness. No such deployment probability is established by this example.

Pass an object with a `histories` list to the interval calculator for this
mode. The optional `unlisted` object has `left` and `right` intervals,
each bounding that arm's total unlisted probability. Omitting the object
allows any remaining mass consistent with normalization. An empty named
list is valid. The result reports named row probabilities separately from
the unlisted witness. A top-level list continues to specify exhaustive
support. [Calculator](prefix_distance.py)

## Relaxation 24. Bound advantage from paired complete histories

Fix the bounded input, interactive host strategy and horizon. Let D denote
the total variation distance between the original real and ideal laws of
the complete stopped observation. For this strategy D bounds every final
test. A paired audit can upper-bound D without first assigning probability
intervals to individual histories. The audit must compare exactly what the
observer sees, including clock readings, addressed observations and stops.

At each reachable audit history, confirmed matches on any complete history
may consume at most the probability that either original arm assigns to
that history. One way to justify this is to generate each next pair with
the original arm distributions conditional on the audit past. The two arms
may share randomness and the coupling may change between attempts. A
match consumes common probability mass, so the conditional probability
of an unequal or inconclusive comparison is at least D. Replaying a
previously matching pair can violate this condition even if the first
pair had the correct marginals.

Choose the number of attempts n and error probability alpha before observing
results. Assign each attempt its pair ID before either execution. Capture both
sides through the strategy's stop or the fixed horizon, with the same
observer used by the experiment. Reuse scheduling or clock randomness only
when doing so preserves the original conditional law in each arm. Keep
every attempt under its original pair ID. Write K for the number of unequal or
inconclusive pairs. The Qwen theorem proves that the probability of K at
most k is bounded above by the binomial lower-tail probability with n
trials and parameter D. The induction uses the conditional mismatch bound
at each reachable audit history, allowing dependent trials. Inverting that
tail gives a one-sided confidence upper limit on D. The inversion has
coverage at least 1 − alpha because the tail increases with k and decreases
with D. Choosing a favorable strategy or stopping early after seeing data
requires a separate statistical argument. [Qwen theorem](isolated_qwen.rs)
and [paired audit proof](read_risk.rs)

Run `python3 prefix_distance.py --pairs audit.json` from this directory.
The object contains `planned_pairs`, a positive integer, `alpha`, an exact
probability string such as `"1/20"`, and `pairs`, an ordered list of that
many objects. Each object has `left` and `right` complete round lists in
the existing history format. Use `null` for a missing or inconclusive arm.
An empty list denotes an observed stop before the first round. Round data
must use a faithful encoding of every visible field. The calculator counts
mismatches and rounds the exact one-sided binomial upper endpoint upward
to the nearest multiple of 2⁻³². The sampling design, capture fidelity and
conditional law premise require external evidence. [Calculator](prefix_distance.py)
and [NIST exact binomial confidence limits](https://www.itl.nist.gov/div898/software/dataplot/refman2/auxillar/exacbino.htm)

For illustration, 100 planned pairs with 100 confirmed complete matches
give a 95% upper limit of about **0.02951305**. This example uses synthetic
data. The available genuine and cover diagnostics do not establish the
audit premise for deployment. A fixed-strategy confidence limit also leaves
the supremum over allowed inputs and interactive strategies unresolved.

## Relaxation 25. Allow bounded error in the audit laws

For a fixed bounded input, host strategy and horizon, let U be the binomial
upper limit from relaxation 24. If the audit can inflate the credited
probability by at most δ across both arms at each reachable audit history,
the confidence upper limit on the original advantage is **min(1, U + δ)**.
The allowance enters once because every trial has conditional mismatch
probability at least D − δ. When D ≤ δ the stated upper limit already covers D.

Concretely, at each attempted pair, let a and b be nonnegative bounds on the
audit mass credited to each complete history on each arm. Let p and q be the
corresponding original distributions. Sum the positive parts of a − p over
all histories and add the analogous sum for b − q. Any uniform upper bound
on that total qualifies as δ. The audit bounds may change with prior trials.
The proof uses the fact that the increase in common mass in each history is
at most the sum of the two arms' positive increases there. For normalized
audit distributions these one-sided sums are the armwise total variation
distances. [Audit error proof](read_risk.rs) and [Qwen theorem](isolated_qwen.rs)

One way to establish δ is to couple each instrumented arm to its original
execution and prove that the two produce identical complete observations
except on a branch of bounded conditional probability. If those probabilities
are at most ε on the left and η on the right, ε + η suffices. The coupling
must include the effect of instrumentation on clock readings, I/O and stops.
The sum is sharp in general. For example, let both audit arms always report
the same history; if the original right arm reports another history with
probability δ, its distinguishing advantage is exactly δ even though every
audit pair matches. [Coupling and sharpness proofs](read_risk.rs)

Pass the separately justified allowance as an optional exact string, for
example `"audit_error_upper": "1/100"`, in the paired audit file. Omitting
it uses the exact-law premise from relaxation 24. With 100 confirmed matches
in 100 planned pairs and a justified allowance of 0.01, the illustrative 95%
upper limit is **0.03951305** (rounded up). This confidence level treats the
allowance as a proven upper bound. A statistically estimated allowance
requires allocation of confidence error to its own calibration. The
deployed profile still lacks a justified numerical allowance and a
qualifying paired audit. [Calculator](prefix_distance.py)

## Relaxation 26. Cover all adaptive strategies with a local certificate

The real and ideal worlds, their original finite-branch probability trees,
the initial states, allowed request/action pairs and round horizon are fixed
before the interactive strategy is chosen. The certificate compares pairs
of internal states and coin-tree nodes. At each such pair it must handle
every allowed next request and action. The proof then bounds the absolute
difference in acceptance probabilities for **every** permitted adaptive
environment, host and final test at once. Choosing to stop at a common
history gives zero further difference. The allowed moves must include the
entire application threat model to obtain its worst-case guarantee.
[Qwen theorem](isolated_qwen.rs)

For each allowed move, assign joint mass to pairs of original branches.
The total assigned to each original branch may be at most its own
probability. A pair earns credit only if both branches produce the same
public observation and addressed replies on this move, including the exact
timestamps. The common environment supplies the same signal. Each paired
branch has a certified continuation bound e, so its credit is its assigned
mass times (1 − e). One minus the sum of those credits bounds the move.
A node budget must cover every allowed move there. A one-sided terminal
node can always be charged one. The assignment may depend on the move and
the two current internal states. It places no restriction on how the host
chooses its next action from the observations. [Local certificate](read_risk.rs)

A sufficient reusable condition is a relation between real and ideal
states and coin-tree nodes. From every related pair, either both have
terminated or, for every allowed move, at least 1 − ε mass yields equal
observations and another related pair. Starting from a related pair gives
a worst-case advantage of at most **1 − (1 − ε)ᵈ** over d rounds. This
uses a conditional bound at every related pair and requires no independence
between rounds. For example, ε = 0.001 and d = 10 would give an upper
bound below 0.009956. The horizon counts interaction rounds, including
host probes. The checked two-action example achieves zero at every finite
horizon by pairing equal fair-coin outcomes for one action and opposite
outcomes for the other. [Invariant and example](read_risk.rs)

Instantiating this result on a deployment requires valid original probability
trees for both worlds and evidence for the local mass bounds for every
allowed move, starting from each allowed initial configuration. A paired
audit of one strategy can bypass many reachable actions. Its confidence
limit alone supplies no bound on those actions. The deployed Qwen profile
still lacks a uniform numerical bound for exact timing, scheduling,
failures, partial I/O and addressed delivery.

## Relaxation 27. Check probability laws only on reachable branches

The uniform Qwen theorem requires each original coin tree to have a valid
probability distribution at every nonterminal node reached with positive
probability before the specified horizon. This condition can be checked
once for all allowed strategies. Rows after the horizon and descendants
of zero-probability branches may be unspecified. For an individual game
the underlying theorem also stops checking an arm when its environment
stops. A globally valid tree satisfies the weaker condition for every
finite horizon. [Uniform Qwen theorem](isolated_qwen.rs)

A positive entry in a move certificate consumes probability on both
original branches. The marginal budgets therefore imply both branches
have positive probability, so their continuation laws are available.
Zero-weight entries contribute nothing to the bound and need no proof of
equal observations or related successors. The proof still checks the
indices and nonnegative mass of every listed entry. The checked example
has an unnormalized row behind a zero-probability branch. The worlds
would return different observations on that branch, yet they have exactly
the same acceptance probability for every strategy and every finite
horizon. [Reachability proof and example](read_risk.rs)

This changes where the deployment must justify its probability laws.
Every possible positive-probability timing, failure or I/O outcome in the
bounded experiment still counts, however rare. An outcome absent in a
finite audit can be excluded only with separate evidence that its
probability is zero.

## Relaxation 28. Charge only opportunities for a discrepancy

For a bounded input and any finite interaction horizon, suppose the initial
related states have at most b remaining opportunities for a discrepancy.
For every permitted request and host action at every related pair, the
certificate chooses one of two rules. An ordinary move must match its full
probability mass, preserving all observations and the remaining count. A
charged move may lose up to ε conditional mass and must decrease the count
on every positive-weight matched continuation. At zero, only the ordinary
rule is available. Both worlds may also terminate together. The count is
internal to the proof and adds no disclosure.

The Qwen theorem then bounds every allowed adaptive strategy and final test
by **1 − (1 − ε)ᵇ** for each finite horizon. An arbitrary number of exactly
matched moves can occur between opportunities. The induction runs over the
interaction horizon so it also covers paths that keep making ordinary moves
without spending any opportunities. With one charged opportunity the upper
bound is ε for every finite horizon. This argument still requires the branch
probabilities on the reachable original trees and the full observation match
on ordinary moves. [Counted certificate](read_risk.rs) and [Qwen theorem](isolated_qwen.rs)

The checked single-slot example uses the existing publication and probe
instruction semantics. Both modeled channels perform the same state update.
One channel can erase a returned sample with probability ε. The first probe
closes the slot. Later probes always return an empty sample, and later
publication attempts retain their original return value. Starting from an
empty slot, the advantage for these instruction results is at most ε for
every strategy and finite horizon. Publishing a value and probing once
attains ε. [Atomic slot](atomic_publication.rs) and [channel proof](read_risk.rs)

In deployment, the single-use slot establishes the count for that source of
discrepancy. Charging the entire application only once would also require
matching or separately budgeting exact timestamps, I/O, failures, addressed
replies and other host-visible effects on surrounding moves. A repeated
probe with a predictable return value can still have a distinguishable
duration.

## Relaxation 29. Account for a persistent session parameter once

Suppose each original experiment samples a parameter once before the
interactive strategy acts. For each parameter value, specify that arm's
original probability, complete startup observations, state or termination,
and conditional continuation tree. A clock phase, scheduling mode or
startup failure can persist for the whole session. The simulator continues
to use its original interface. The parameter is an index in the proof.

Let pᵢ and qᵢ be the two probabilities at index i. On their overlap, certify
a conditional advantage bound eᵢ that holds for every allowed adaptive
strategy. A credited pair needs equal complete startup observations and
either two stopped arms or a certificate for their live successors. A
pair with eᵢ = 1 receives no credit. Then one upper bound for every
strategy and final test is **1 − Σᵢ min(pᵢ, qᵢ)(1 − eᵢ)**. Each arm uses
its own conditional law. A posterior change in the parameter distribution
after a host probe adds no separate charge because each conditional bound
already covers the whole adaptive continuation. The decomposition must
reproduce the original experiments, including everything the observer
sees before the first probe. [Session theorem](isolated_qwen.rs)

For example, suppose a phase in integer ticks is uniform over W consecutive
values in both arms and the windows are displaced by K ticks. If shared
phases have conditional bound e, the session bound is
**1 − max(W − K, 0) / W × (1 − e)**. With 1,000 ticks, a shift of 3 ticks
and exact matching at shared phases, the bound is **0.003**, regardless of
the number of reads through any finite horizon. When the exact phase is
observable, testing for a phase in the real-only part of the window attains
that bound for e = 0. [Window overlap and attaining test](read_risk.rs)

This accounts for a persistent offset only to the extent established by the
original joint laws. In a checked two-read model with different deterministic
inter-read spacings, subtraction cancels an arbitrary persistent offset and
the acceptance gap is one. The deployed timing proof still needs the
conditional law of elapsed time together with scheduling, partial I/O,
failures and addressed replies. [Elapsed-time counterexample](read_risk.rs)

## Relaxation 30. Use the joint law of exact timestamps and observations

For a fixed input and interactive strategy, encode a complete stopped history
by its first observed tick, the signed offsets of all later readings from
that tick, and its remaining observations. Adding the first tick back recovers
every original reading. The first timed round has offset zero. A history with
no readings uses a single dummy anchor of zero. These conventions give each
history a unique representation. Signals, public metadata, addressed replies,
missing readings and stops remain part of the comparison. This removes the
need to assume independent elapsed times or a spacing pattern shared by both
experiments. The joint law of these observations still needs evidence.
[Encoding and overlap proof](read_risk.rs) and [Qwen theorem](isolated_qwen.rs)

The calculator can sum the common mass across a consecutive range of first
ticks at once. Within a range of L distinct complete histories with constant
per-history masses p and q, the contribution is L × min(p,q). Summing over
disjoint ranges gives the exact worst-case final-test advantage as one minus
the common mass when the histories exhaust both laws. Certified per-history
lower bounds instead give an upper bound on advantage. An omitted history
receives zero credit. Single-tick ranges represent arbitrary finite joint
laws. Long constant ranges avoid enumerating individual clock ticks.

Run `python3 prefix_distance.py --timing-bands FILE`. Supply an object with
`left` and `right` lists. Each row has `rounds` in the existing history
format, `offsets` (one integer or null per round), `first_tick` (a half-open
integer interval), and `mass` (an integer or exact fraction string for the
whole row). Each expanded public observation consists of the supplied public
metadata and its reconstructed timestamp or null. For an untimed history,
use `[0,1]`. The calculator sums overlapping rows on each arm before taking
the minimum. The default requires total probability one on both sides.
With `"partial": true`, each arm may specify less mass, provided the sum of
all its contributions to each history is a certified lower bound. Independent
lower estimates of the same mass cannot be counted twice. [Calculator](prefix_distance.py)

Even exact timing marginals can miss a complete difference. Consider three
equiprobable pairs of clock readings in each arm. The real pairs are (0,4),
(1,3), (2,5). The ideal pairs are (0,3), (1,5), (2,4). The distributions
of the first reading, the second reading and the elapsed time all agree
separately. The supports of the complete pairs are disjoint, so their exact
distinguishing advantage is one. [Regression cases](test_timing_bands.py)

The forwarding collector samples the monotonic clock after each frame's
`sendall` returns. In the fixed-report accepted fixtures, the genuine
request-to-response and response-to-receipt intervals were 180,997,737,335
and 314,328 ns. The cover intervals were 180,997,727,054 and 300,868 ns.
A common clock shift preserves each interval, so it cannot align these two
recorded traces. These runs identify concrete observations to model. They
supply no probabilities for the original deployment laws.
[Collector](capture_mailbox_transport.py), [genuine trace](fixed-report-accepted-genuine-fixture/transport.json)
and [cover trace](fixed-report-accepted-cover-fixture/transport.json)

## Relaxation 31. Use total probability and a cap within each timing band

For a fixed bounded input and interactive strategy, choose disjoint groups
of complete histories. In a group of N histories, certify that the real
arm assigns at least L total probability to the group and at most U to any
one member. Give corresponding bounds R and V for the ideal arm. The
probabilities within a group may be nonuniform and the arms may distribute
their mass differently. All observations, including clock readings,
stops and addressed replies, remain part of a history.

Let k be the number of members with more real than ideal mass. In the
remaining members, at least max(0, L − kU) real mass counts toward the
overlap. In the first k members, at least max(0, R − (N − k)V) ideal mass
counts. The sum of these two quantities, minimized over integer k from
zero through N, is guaranteed common mass. Add the credits for disjoint
groups and subtract from one to bound the original Qwen final-test
advantage. A group can receive zero credit, and the two arms may have
disjoint observations outside all the groups. [Qwen theorem](isolated_qwen.rs)
and [group proof](read_risk.rs)

The minimized expression is convex in k. The calculator evaluates the
endpoints and integers adjacent to its two possible breakpoints. Verus
proves that checking both available neighbors of the reported minimizing
split suffices for all k. With three possible histories, unit mass in each
arm and cap 0.6 per history, the advantage bound is **0.6**. It is attained
by the laws (0.6, 0.4, 0) and (0, 0.4, 0.6). [Calculator](prefix_distance.py)

Run `python3 prefix_distance.py --timing-capacities FILE`. Supply a list of
bands with the same `rounds`, `offsets` and half-open `first_tick` fields as
in relaxation 30. Each band has `left` and `right` objects, each containing
`mass_floor` and `tick_cap` as exact probabilities. Overlapping bands for
the same template are rejected. For example, over a trillion ticks, a
certified floor of 0.98 in each arm and a cap of 1.05 divided by a trillion
per complete history give an advantage of at most **0.09**. These are
illustrative premises.

A cap can come from a single visible field. Every complete history implies
a particular value of that field, even when the rest of the observations
depend on it. More generally, suppose all executions producing a given
history are consistent with at most K consecutive ticket values, each with
unconditional probability at most u. That history has probability at most
Ku. This also covers ticket-dependent lateness when a certified time window
limits which tickets could produce the observation. [Projection and ticket proofs](read_risk.rs)

The padded-notification client maps a uniform four-byte draw to 2²⁷
equiprobable target offsets. In the fixed-cutoff profile, a complete history
that contains the exact requested target identifies one offset. Its original
probability is therefore at most 2⁻²⁷ under the fresh uniform draw premise.
This applies to unconditional mass, including attempts that never reach the
target. Conditioning on successful delivery would require a new argument.
If a group nominates one complete history per offset and the two original
arms put at least 1 − α and 1 − β of their mass on that group, the advantage
is at most min(1, α + β). Certifying those two floors is still necessary.
An arrival timestamp alone also needs evidence linking it to the target.
[Target mapping](checkpoint_padding.rs) and [padded client evidence](README.md#notification-timing-relative-to-the-armed-target)

## Relaxation 32. Calibrate group probabilities from separate arm runs

Fix the bounded input, strategy, horizon, group of complete histories and
sampling plan before collecting evidence. The two arms can generate their
own target offsets, with different numbers of attempts. Score a hit when
the observed complete stopped history belongs to the group. Count misses
and inconclusive attempts against that arm. A predictable release bit,
target or packet prefix alone cannot establish membership in a complete
history. The two arms can be run in separate batches.

Let C be the sum over the group of certified per-history upper bounds, each
valid for both original arms. If p and q are the original probabilities of
missing the group, then the worst-case final-test advantage at this strategy
is at most min(1, C − 1 + p + q). Within the group, the sum of the larger
of the two masses at each history is at most C. Subtracting that sum from
the two group probabilities gives a lower bound on their common mass.
The argument gives no credit to outcomes outside the group.
[Qwen application theorem](isolated_qwen.rs) and [group bound](read_risk.rs)

For each arm, conditional on its audit history, the probability credited as
a hit may exceed the original group probability by at most a separately
justified allowance. Original-law sampling with faithful capture permits
zero allowance. Each arm's lower tail for the number of misses is bounded
by a binomial tail using the original miss probability minus its allowance,
floored at zero. The calculator inverts those two tails, charges each
allowance once, and adds the two error probabilities for simultaneous
coverage. This works without independence between the two campaigns.
The confidence statement assumes the cap and sampling allowances are
valid throughout. If the inferred mass floor exceeds the common cap, the
calculator flags conflicting evidence and returns the trivial upper bound.

Run `python3 prefix_distance.py --group-audit PLAN.json SAMPLES.json`.
The plan contains a `bands` list using the timing templates of relaxation
30 with a common per-history `tick_cap` for each disjoint band. It also
contains `left` and `right` objects, each with an integer `planned`, an
exact error probability string `alpha`, and an optional exact probability
string `hit_inflation_upper` (default zero). The samples file contains
`left` and `right` lists of complete round lists in attempt order. Each
public field has `observation` and `tick`, where the latter is an absolute
nonnegative integer or null. A null attempt means inconclusive. An empty
round list records an observed stop before the first round. The plan file
is separate so its exact contents can be committed before the runs.
[Calculator](prefix_distance.py) and [regression tests](test_group_audit.py)

For C = 1, zero sampling allowances, and an error probability of 1/40
per arm, 100 confirmed hits in 100 planned attempts per arm would yield a
95% advantage upper limit of 0.072434 (rounded up). With 736 such attempts
per arm it would fall below 0.01. With 735, it would give about 0.010013. These
are sample-size calculations. The checked-in diagnostic runs do not
establish either confidence limit for the deployment.

## Relaxation 33. Inspect separate arm audits through stopping

A group audit can stop when it reaches a desired confidence upper limit or
when the collection budget runs out. Fix the group, input, strategy,
per-history caps, arm-specific error probabilities and sampling allowances
before collecting the evidence. For each sequential arm also choose a
stake s between zero (exclusive) and one (inclusive). At each attempted
run, the hit-inflation bound must hold given the information used to select
the next attempt. Include every attempted run through the stopping point,
including null captures and failures. The number of attempts can depend
on the observed results.

To test a candidate miss probability p, start with capital equal to the
arm's error probability α. Multiply it by 1 + sp on a confirmed hit and
by 1 − s(1 − p) on a miss. When the true conditional miss probability is
at least p, the conditional expected multiplier is at most one. Verus
proves that the probability of ever reaching capital one through any
finite horizon is at most α. The recursion permits the audit to terminate
at a reached history. The crossing events increase with the horizon, so
the same probability bound applies to their union. Inverting the test at
the inspected prefix therefore retains coverage under optional stopping.
Combining the two arm limits and any certified hit inflation uses the
application theorem of relaxation 32. [Crossing proof](read_risk.rs) and
[Qwen application theorem](isolated_qwen.rs)

In a `--group-audit` plan, replace an arm's `planned` field with an exact
`stake` string, for example `{"alpha":"1/40","stake":"1"}`. The samples
list is that arm's contiguous prefix in attempt order. An empty prefix
gives no positive mass floor. One arm may retain a fixed plan while the
other uses sequential sampling. The calculator evaluates the product
with integer arithmetic and rounds the inverted upper limit outward.
Restarting the audit from a favorable suffix, changing the group or stake
after inspecting observations, or omitting attempts requires separate
statistical accounting. [Calculator](prefix_distance.py)

With total cap one, zero hit inflation, a stake of one and error
probability 1/40 per arm, 740 confirmed hits in 740 attempts per arm give
a 95% advantage upper limit below 0.01. At 739 per arm the limit is
above 0.01. These are planning figures for the complete-history audit.
The deployment still needs original-arm sampling evidence and outcomes
for the chosen group.

## Relaxation 34. Measure overlap at exact histories

Separate original-arm audits can dispense with the external upper bound on
each history's probability. Predeclare a finite list of distinct complete
histories, retaining all host-visible timestamps, actions, stops and
addressed observations. For each history h, estimate a simultaneous lower
mass bound L(h) on the real arm and R(h) on the simulated arm. Each history
contributes at least min(L(h), R(h)) to their common probability mass.
Subtract their sum from one to bound the advantage of any final test for
the audited strategy and input. Unlisted histories receive zero credit.
The application theorem checks this inequality for arbitrary row floors.
[Qwen application theorem](isolated_qwen.rs) and [overlap proof](read_risk.rs)

Run `python3 prefix_distance.py --atom-audit PLAN.json SAMPLES.json`. The
plan's `histories` array uses the same complete round lists as the samples.
The `left` and `right` configurations and samples follow relaxations 32
and 33. The calculator divides each arm's error probability equally among
the listed histories and uses every attempt for every history. For each
singleton, apply the fixed or sequential group miss bound with that
singleton's conditional hit-inflation allowance (the arm's configured
allowance must hold for each listed singleton). A union bound gives
simultaneous coverage even though the counts reuse trials. A null capture
is a miss for every history. An observed empty history can earn credit
only if it is listed. [Calculator](prefix_distance.py)

For one predeclared exact history, sequential stake one, zero inflation,
and error probability 1/40 on each arm, observing that history on all 371
attempts per arm gives a 95% advantage upper limit of 0.009993 (rounded
up). At 370 it is above 0.01. This calculation requires repeatability down
to the observed ticks. If the arms always use distinct ticks, overlapping
untimed outcomes alone earn zero credit. No original-arm campaign is
claimed here.

## Relaxation 35. Discover exact histories during collection

The two arms can each register an exact history the first time they see
it. Registration uses the full observation, including its ticks. Number
discoveries in each arm starting at one. For discovery number j, allocate
the fraction 1/(j(j+1)) of that arm's error budget. Start its sequential
test on the next attempt. Count every subsequent attempt through the
inspection point, including null captures and different histories. Join
the resulting lower bounds by exact history across arms. A history seen
on only one arm earns zero credit.

At the prefix where rank j is assigned, its identity is known. Conditional
on that prefix, the future miss law from relaxation 33 applies to that
chosen history. The inflation allowance must hold given all the information
used to select and monitor the history. Verus bounds the crossing probability
at activation and propagates that bound back through the discovery tree.
A branch on which rank j never appears contributes zero. Through rank J
the allocated fractions sum to 1 − 1/(J+1), by telescoping. A union bound
over ranks and arms gives simultaneous coverage under continued inspection.
Relaxation 34 then converts the mass floors to an application advantage.
This permits different discovery orders and counts on the two arms.
[Discovery proof](read_risk.rs) and [application theorem](isolated_qwen.rs)

For `--atom-audit`, replace the plan's `histories` with `"discover": true`
and give each arm a sequential `stake`. Each result identifies the history
by its first attempt number in that arm's input. The discovery, earlier
misses, and earlier null captures contribute no evidence to that history's
new test. As before, keep the input, host strategy, per-arm error budgets,
stakes and allowances fixed. With stake one and zero inflation, if both
arms always return the same exact history, the 95% upper limit first
falls below 0.01 at 442 attempts per arm (error probability 1/40 each).
One attempt names the history and the other 441 estimate its mass. This
is a sample-size calculation for that scenario. [Calculator](prefix_distance.py)

## Relaxation 36. Allow outcome-dependent capture loss

A collector can retain a complete original history or report the attempt
as inconclusive. For any selected group or singleton, the resulting miss
indicator is the logical OR of the underlying miss and the erasure. Under
the same attempt probabilities, the observed conditional miss probability
can only increase. Verus propagates this order through every reachable
branch of both the fixed-count and sequential sampling laws. Erasures can
depend on the secret outcome, the current observation and earlier attempts.
There is no completeness-rate or independence assumption on erasures.
The application audit then uses the same hit-inflation allowance as before
erasure. The CLI's null row represents the erased attempt. [Proof of
erasure preservation](read_risk.rs) and [audit calculator](prefix_distance.py)

This reduction requires that counted hits really occurred, that all attempts
are included through the stated stop, and that the sampling law used for
the underlying attempts holds given the information used by the auditor.
A failed capture cannot be dropped from the attempt list. Recording only
the clock and socket cannot confirm an entire history. If instrumentation
changes the execution law or a parser attributes a different history to an
attempt, those effects still need to be bounded.

## Relaxation 37. Bound attempts when records disappear

For a predeclared group or exact history, the collector can lose whole
attempt records, including their positions and outcomes. Supply an upper
bound U on the number of attempts in the original prefix and distinct
witnesses for the retained hits. If h hits are confirmed, score h hits
and U − h misses. The retained subset can even be selected after inspecting
the outcomes. No record of a failed launch is needed if the budget covers
it. A hit-inflation allowance for the underlying audit still applies.

With a fixed budget N chosen before sampling, use U = N even if the
campaign stopped early. The proof completes each stopped branch with
deterministic misses through slot N, preserving the original branch
probabilities up to the stop. Its binomial upper limit therefore covers
the actual audit. Inspection at multiple points with that same budget is
valid: any reported hit count is at most the total number of underlying
hits through the final stop. With a sequential stake, U may change at
each inspection if it bounds the actual number of attempts through that
inspection. The hit multiplier is at least one and the miss multiplier
is between zero and one. Dropping hits or increasing the denominator only
reduces the capital for any candidate probability. Crossing the threshold
using the retained evidence thus implies a crossing in the actual prefix.
[Slot and capital proofs](read_risk.rs) and [application theorem](isolated_qwen.rs)

For either arm in `--group-audit` or predeclared `--atom-audit`, the
samples entry may have this form. The example records a confirmed empty
history from one launch and leaves up to eleven other launches uncredited.

```json
{"attempts_upper":12,"retained":[{"attempt_id":"launch-4","history":[]}]}
```

The calculator rejects repeated identifiers within an arm. The evidence
source must bind each credited identifier to a different actual attempt
and its history. One way to justify the count is to restrict the trusted
launcher to N preallocated output paths in an epoch: the mailbox capture
exclusively creates its directory before starting the execution. This
argument requires that the launcher uses only those paths, directories
are never removed for reuse during the epoch, and every retry consumes a
slot. Counting surviving result files alone gives no upper bound on
attempts. Online discovery still uses ordered prefixes because the choice
of target depends on which histories were observable when the test began.
[Capture entry point](capture_mailbox_real.py) and [calculator](prefix_distance.py)

For a single predeclared exact history, take a fixed budget of 1,000 per
arm, error probability 1/40 per arm and zero inflation. With 999 distinct
confirmed hits on each arm and no information about the remaining slot,
the 95% advantage upper limit is 0.005559 (rounded up). This is a
sample-size calculation for one input and host strategy.

## Relaxation 38. Enforce the fixed launch budget

A trusted local campaign controller now enforces the attempt upper bound
used in relaxation 37. Initialize it once with a fixed-count group or
predeclared exact-history plan. It retains the plan, a campaign identifier,
and an append-only record of reservations in a private SQLite database.
Each enrolled mailbox capture reserves a slot before validating the client
or starting the worker, relay, or client inside the capture. Genuine takes
a left slot and cover a right slot. A write transaction checks the budget,
records the unique output path and slot, and commits before capture can
proceed. A later failure spends the slot. Look up attempt identifiers in
the trusted controller by capture path, including when the directory was
never created.

Verus proves that in every prefix, the number of starts is bounded by the
number of committed slots, which is bounded by the fixed budget. Starts
can occur in a different order from commits. A slot can remain unused
forever. This justifies completing unused slots with misses in the
application audit under the following implementation assumptions: all
counted executions enter through the enrolled launcher for this campaign,
a successful reservation permits one execution, and the trusted database
and filesystem preserve committed state across retries. Keep the ledger
on trusted local storage and use the original campaign throughout the
audit. Restoring an earlier snapshot or selecting a favorable campaign
would require additional accounting. Initializing a new directory creates
a new campaign. The ordinary capture path is still available for separate
diagnostics.
[Reservation proof](read_risk.rs) and [controller](audit_campaign.py)

Run these commands from this directory, using the existing capture arguments
and a fresh output path for each attempt:

```sh
python3 audit_campaign.py init CAMPAIGN PLAN.json
python3 capture_mailbox_real.py PORT OUTPUT CLIENT POLICY --preloaded-role genuine --shadow-assets WORKER WEIGHTS ENCODER --campaign CAMPAIGN
python3 audit_campaign.py id CAMPAIGN OUTPUT
python3 audit_campaign.py score CAMPAIGN HISTORIES.json
```

Use `--preloaded-role cover` for the right arm. `HISTORIES.json` maps
attempt identifiers to independently certified complete histories. An
empty object yields no credit. The scorer uses the stored plan and
rejects unknown identifiers, duplicate keys, and identifiers issued by a
different campaign. A reservation certifies permission to run. Each hit
still needs evidence for the actual original history, and any effects
of admission and instrumentation on the sampling law remain in scope.
[Capture entry point](capture_mailbox_real.py) and [concurrency and crash tests](test_audit_campaign.py)

## Relaxation 39. Certify group membership from partial observations

A group audit can use a sound set of possible complete histories for
an attempt. A hit requires every possibility to belong to the predeclared
group. The true history can have a different exact timestamp in each arm.
When the set crosses the group's boundary, the calculator gives the
attempt zero credit. For each credited attempt the collector must justify
that its set contains the actual stopped history, including the addressed
and host observations. Uncertainty about the number of rounds or an
observation can be represented by multiple alternatives if these exhaust
the possibilities. Missing a possible completion could create a false hit.

Verus proves that counting these hits can only increase the conditional
miss probability at each reached branch. The result preserves the fixed
and sequential group audit laws with the same hit-inflation allowance.
The application theorem still compares the distributions of exact histories
and uses the common per-history caps. A time window in the evidence
changes neither the host's clock nor its final test.
[Enclosure proof](read_risk.rs) and [Qwen application theorem](isolated_qwen.rs)

In `--group-audit` samples, a row may supply a nonempty `possible_bands`
array. Each member has the same `rounds`, `offsets`, and half-open
`first_tick` interval as a plan band. Caps belong to the plan. The scorer
checks the entire union of possible histories. Adjacent plan intervals
for the same complete shape can jointly cover an observation, even when
their caps differ. The original caps still contribute separately to
the advantage calculation. Campaign scoring accepts this representation
in the history field for a registered attempt under a group plan.
[Calculator](prefix_distance.py) and [regression tests](test_group_audit.py)

For example, suppose the group admits the ticks [0,4) and [4,8) for one
complete single-round shape, with a certified cap of 1/8 on each tick
in each arm. A same-shape capture locating the tick in [2,6) confirms
membership. A capture locating it only in [7,9) earns zero credit. With
1,000 fixed attempts on each arm, 1,000 confirmed hits on the left and
999 on the right, zero inflation and error probability 1/40 per arm, the
95% advantage upper limit is 0.009242 (rounded up). This is a calculation
under the stated caps. The existing live clock samples alone do not
enclose all the host and addressed observations in a stopped execution.

## Relaxation 40. Use conditional overlap inside a timing window

A report that always locates the history in the same two-tick window is
compatible with every exact distinguishing advantage d between zero and
one. Let the real execution always produce the first tick and the ideal
execution produce the second with probability d. The window has
probability one on both arms. Testing for the first tick gives gap d,
which is also the total variation distance. This remains true with
arbitrarily many sound window reports. [Two-tick proof](read_risk.rs)

A different source of evidence can remove the per-history caps. Let L and
R be simultaneous lower bounds on the probability of entering the group.
Conditional on entry, let the two distributions over **complete exact
histories** have common mass at least γ (equivalently, total variation
distance at most 1 − γ). The application advantage is then at most
1 − min(L,R)γ. Each exact history contributes at least min(L,R) times
its smaller conditional mass. Summing proves the bound without assumptions
about the distributions outside the group. A zero group mass earns no
credit. If the group contains only one history, γ = 1 suffices automatically.
The same proof accepts any two nonnegative components dominated by the
original row probabilities after scaling. [Component proof](read_risk.rs)
and [Qwen application theorem](isolated_qwen.rs)

For a group audit, each band's `tick_cap` is optional and defaults to one.
The optional plan field `conditional_overlap_floor` is an exact probability
string for the whole group. Its default is zero for a group with multiple
histories. The calculator takes the better of the cap and conditional
overlap bounds using the same simultaneous group mass estimates. The
stated confidence level assumes the supplied overlap floor and any caps
are valid. If they come from a separate confidence procedure, its failure
probability needs to be included. One way to justify γ = 1 is a proof that
conditional on group entry, both paths sample the same joint law of all
exact observations. Matching only the conditional clock marginal is
insufficient when other observations can differ.
[Audit calculator](prefix_distance.py)

For a two-tick group with no supplied cap, 1,000 confirmed window hits
per arm, fixed counts, zero inflation and error probability 1/40 per arm,
the upper limit is one from group membership alone. An independently
justified γ of 0.999 gives a 95% upper limit of 0.004679 (rounded up)
for that input and host strategy. These are illustrative premises.

## Relaxation 41. Audit agreement with the realized timing ticket

For each arm, predeclare a map from ticket values to complete stopped
histories. A confirmed hit requires an actual ticket and its matching
history from the same attempt. The maps can differ between arms. Several
tickets may nominate the same history, some tickets can be omitted, and
the chance of meeting the nomination can depend arbitrarily on the ticket.
This uses unconditional ticket probabilities and dispenses with a
separately supplied conditional overlap floor inside a timing window.

Let A(h) and B(h) be the nominal mass budgets obtained by summing the
ticket bounds of all preimages of history h on each arm. The genuine mass
credited to h is bounded by both A(h) and the original probability of h.
The analogous statement holds on cover. Let L and R be simultaneous
lower bounds on the total credited masses. The guaranteed overlap is at
least the sum of min(A(h),B(h)), minus the two shortfalls sum(A) − L and
sum(B) − R, floored at zero. Verus proves the projection bound and the
row-wise inequality that lifts it to the Qwen final-test advantage. All
timing, scheduling, ciphertext and addressed fields in the original
history count toward the match. A ticket visible in the original view
also has to be represented there.
[Ticket proof](read_risk.rs) and [application theorem](isolated_qwen.rs)

Run `python3 prefix_distance.py --ticket-audit PLAN.json SAMPLES.json`.
Alongside the usual `left` and `right` audit configurations, the plan
has a `tickets` object containing one map per arm. Each map declares a
positive integer `width` W and a `rows` array. Each row has a disjoint
half-open `tickets` range within [0,W), together with `rounds`, `offsets`
and `first_tick`. A first-tick interval of length one specifies a constant
history for that range; an interval as wide as the ticket range advances
the first tick by one per ticket. The nominal calculation sweeps ranges
and sums overlapping output mass. Each ticket used in the map needs an
unconditional original-arm probability at most 1/W. The padded client's
27-bit mask provides this under a fresh uniform 32-bit draw. The proof
also accommodates attempts that never reach the draw, provided those
attempts earn zero credit and the unconditional ticket bounds hold.
[Native target map](checkpoint_padding.rs) and [calculator](prefix_distance.py)

A sample is null or an object with `ticket` and its certified `history`.
The fixed-budget campaign scorer accepts the same object for a registered
attempt. Separate-arm fixed, sequential and sparse evidence rules apply.
The sampling allowance must cover overcredit of the joint ticket-and-history
match, including any error in associating a draw with an attempt.
A capture that knows only the target or the notification arrival cannot
stand in for the nominated complete history. In the archived padded pair
the arrivals were 509,522 ns and 993,631 ns after their respective targets,
and the offer lengths also differed. Their two post-target lags alone
preclude a common fixed-lag template fitting both records.
[Recorded observations](clock183-cover-fixture/comparison.json)

For an illustrative single-round game with W = 2²⁷, consider maps that
differ by a one-tick translation of the complete history. Their nominal
overlap is (W − 1)/W. If both arms confirm their own nominations in all
1,000 fixed attempts, with zero inflation and error probability 1/40 each,
the 95% advantage upper limit is 0.007365 (rounded up). This calculation
supplies no complete-history confirmations for the deployment.

## Relaxation 42. Compare the ticket sources directly

The realized-ticket audit can dispense with uniformity. Use the same
ticket identifiers on both arms. A ticket is eligible when both
predeclared maps nominate the same complete stopped history for it.
On each arm credit an attempt only when its actual ticket is eligible
and its complete history equals that nomination. Eligibility can vary
with the ticket. Private work, failure and the rest of the observation
may depend on it. Unmapped tickets and misses stay in the denominator.

For eligible ticket i, let P(i) and Q(i) be its unconditional probabilities
in the original left and right experiments, and u(i) and v(i) the masses
of genuine matches. Let δ bound the sum over eligible tickets of
max(Q(i) − P(i), 0). A total variation bound on the full ticket laws is
sufficient. If they have the same law, δ is zero even for a deterministic
or highly biased source. Sum(P) on the eligible tickets is at most one,
including when some runs never draw. At each ticket the shared credited
mass is at least u(i) + v(i) − max(P(i), Q(i)). Projecting through the
common nomination preserves that much shared history mass, including
when several tickets nominate one history. Thus simultaneous hit floors
L and R give advantage at most min(1, 2 − L − R + δ).
[Ticket and projection proofs](read_risk.rs) and [Qwen application theorem](isolated_qwen.rs)

To use this comparison, include the exact probability string
`ticket_excess_upper` in a `--ticket-audit` plan before collecting the
evidence. It selects the shared-nomination hit rule. Omitting the field
retains relaxation 41's nominal calculation, which can also match mass
from different tickets. The fixed-budget campaign scorer supports the
same plan. The supplied allowance must apply to the original ticket
laws. Conditioning on successful captures can change those laws.
Unverified differences in how often each path reaches the draw also
matter. The two observed offsets in the 183-second fixture establish
neither a source-law difference nor its absence.
[Calculator](prefix_distance.py) and [archived draw observations](clock183-cover-fixture/comparison.json)

With 1,000 fixed attempts and 1,000 confirmed shared nominations per arm,
zero hit inflation and error probability 1/40 per arm, the 95% advantage
upper limit at δ = 0 is 0.007365 (rounded up). A one-sided excess allowance
of 0.001 gives 0.008365. The upper limit remains below 0.01 for
δ < 0.00263583216. These are illustrative limits for one input and host
strategy. They require faithful joint ticket-and-history confirmations.

## Relaxation 43. Audit the distribution of predicted histories

Ticket distributions may now be unrelated, even supported on disjoint
sets. Apply each arm's predeclared map to its observed tickets and estimate
the probabilities of the resulting **predicted complete histories**. The
realized tickets on the two arms can differ whenever their predictions
agree. Compare the predictions with actual histories using a separate
per-arm bound on incorrect nominations.

For each scored history h, let L(h) and R(h) be simultaneous lower bounds
on its prediction probabilities. A prediction of h either occurs as h
or contributes to the error mass in that bin. The bins of incorrect
predictions are disjoint. If the total error masses are at most e and f,
the application advantage is at most
min(1, 1 − Σ min(L(h),R(h)) + e + f).
Verus derives the per-bin premise from the joint law of predicted and
actual histories and counts each incorrect nomination only once per arm.
A mapper may have collisions, and unmapped tickets earn zero overlap.
The proof retains the observer's exact timing and addressed fields.
[Prediction certificate](read_risk.rs) and [Qwen application theorem](isolated_qwen.rs)

For `--ticket-audit`, supply the two usual `tickets` maps and a
`predictions` object containing either `histories` or `"discover": true`
as in the atom audit. Each arm's ordinary `alpha` covers its predicted
mass floors. Supply one additional field per arm:

- `mismatch_upper` is an exact string giving a certified upper bound on
  the unconditional mass of incorrect scored predictions. Rows may contain
  only `ticket`. Confidence statements using an external estimate must
  account separately for its failure probability.
- `check_alpha` allocates an additional error probability to measuring that
  upper bound on the same attempts. A row can include its certified
  `history`. A scored prediction with missing, inconclusive or different
  history counts as a potential error. A witnessed unmapped ticket, or
  one predicting a history outside a fixed target list, earns no overlap
  and incurs no error. A completely missing row is a potential error.
  With discovery the error check covers all mapped predictions.

The calculator adds the error probabilities for both arms and both kinds
of measurement, allowing arbitrary dependence between the checks. The
per-arm sampling allowance must cover overcredit for each event actually
measured. Fixed-budget sparse samples and sequential discovery keep their
previous accounting rules. Campaign scoring reads the same stored plan.
[Audit calculator](prefix_distance.py) and [campaign controls](test_audit_campaign.py)

For example, suppose each arm always predicts the same single predeclared
history, using disjoint ticket ranges. With 1,000 observed predictions
per arm, zero inflation, error probability 1/40 per arm and a separately
certified error mass of 0.001 per arm, the 95% upper limit is 0.005683
(rounded up). With the error measured instead, splitting 0.05 equally
among four fixed-count checks and confirming every prediction and actual
history gives a bound below 0.01 at 1,313 attempts per arm. These are
planning figures. Disjoint ticket ranges can yield the same complete
history only if those different ticket values do not themselves appear as
different host-visible fields. The live padded target remains in scope
whenever the host observes it.

## Relaxation 44. Use direct observations on either arm

An arm that supplies certified complete histories needs neither a timing
ticket nor a prediction-error estimate. Set its entry under `tickets` to
`null`, give it the ordinary atom-audit configuration, and pass its
observed round lists or null attempts. The other arm can still supply
ticket-only evidence with a certified error cap, or measure its error
with checked observations. The two arms can use different instruments.
Their sampling and witness guarantees still apply separately.

The application theorem now uses an additional overlap bound. For each
history, subtract each arm's total prediction-error cap from that arm's
predicted mass floor and clip at zero. The resulting floor is valid for
the actual history because that history's share of wrong nominations is
at most the total error. Sum the smaller of the two corrected floors over
shared histories. Directly observed mass floors have zero correction.
The calculator takes the larger of this overlap and the aggregate overlap
in relaxation 43. Both follow from the same simultaneous confidence
event, so choosing between them spends no additional error probability.
[Checked bounds](read_risk.rs) and [application theorem](isolated_qwen.rs)

With the single-history design and measured errors from relaxation 43,
1,313 confirmations per arm give a 95% advantage upper limit of
0.006664 (rounded up). The first count below 0.01 is 875 per arm.
The 1,000-attempt design with externally certified error 0.001 per arm
gives 0.004683 (rounded up). These are illustrative fixed-input,
fixed-strategy limits. The archived genuine and cover executions both
reported checkpoint bit zero, but their respective offer lengths were
4,670 and 4,669 bytes. Decoding the attestation payload in the archived
offer frames gives certificate lengths of 640 and 639 bytes, respectively.
That public difference alone rules out credit for equality of the complete
histories in this pair.
[Archived comparison](clock183-cover-fixture/comparison.json)

## Relaxation 45. Audit a prefix and certify its continuation

Fix a public round count before collection. Partition complete stopped
histories by their first rounds through that cut. A history ending before
the cut is its own class. A class reaching the cut includes every
continuation consistent with it, including a stop immediately at the cut.
The partition retains the signals, addressed observations, public fields
and exact times in those rounds.

For each listed prefix, let L and R be lower bounds on its unconditional
probability on the two arms, and let C bound from below the overlap of
their complete histories conditional on that prefix. The application
advantage is at most **1 − Σ min(L, R) C**. In the finite theorem the
histories in each class are numbered together. Each original history
mass dominates its arm's prefix floor times its conditional mass. The
theorem takes the smaller product bound and sums over disjoint classes.
Unlisted classes contribute zero. This permits different continuation
bounds for different prefixes, arbitrary dependence between the offer
and later events, and unequal prefix probabilities. A certified early
stop has C = 1 because its class contains a single history.
[Probability proof](read_risk.rs) and [Qwen application theorem](isolated_qwen.rs)

Run `prefix_distance.py --prefix-audit PLAN.json SAMPLES.json`, or use
the fixed-budget campaign scorer. The plan supplies `cut`, the usual
`left` and `right` sampling configurations, and a `prefixes` array.
Each row contains `rounds`. A row of exactly `cut` rounds also requires
a certified `continuation_overlap` probability string. A sample can be
a complete stopped round list, a witness `{"prefix": [...]}` of exactly
the cut length, or null. A shorter prefix-only witness cannot establish
an early stop. The reported confidence covers the prefix mass floors.
Any estimated continuation bound needs its own simultaneous coverage.
A continuation guarantee must use the original conditional distribution
of the retained state, including keys, queues and times at handoff.

The reference service sends its offer before reading the application
request. The preloaded capture launcher nevertheless prepares input and
role-specific worker resources before contact. Protocol order therefore
removes the request payload as a direct input to the service's offer
encoder. Proving a common law for the observed handshake still requires
the challenge, issuer, partial I/O, timing and early stops. In the archived
clock183 pair the framed challenges already differ at their first payload
byte and the framed offers differ at the fourth length byte. This pair
cannot certify a shared exact handshake prefix. The theorem can credit
a shared law without independent captures repeating the same certificate.
[Service order](../../tee/boundary/src/effects.rs) · [Launcher](capture_mailbox_real.py) · [Archived comparison](clock183-cover-fixture/comparison.json)

## Relaxation 46. Derive the initial challenge bytes at a stopped write

The fixed-input and early-cutoff client ELF audits follow the common
handshake into the default resolver's random-source vtable, through the
32-byte fill and the successful return of both 16-byte halves, to the
nonce argument of the framed TCP writer. The writer offers the four-byte
big-endian length 32 and then the filled buffer. A positive short write
advances the cursor by its returned count. The existing role-entry checks
place authentication before either role reads the bounded prompt.
[Fixed-input ELF audit](check_preloaded_input.py) · [Early-cutoff ELF audit](check_early_cutoff.py) · [Source emission contract](../../tee/boundary/src/effects.rs)

For the ordered stream at one endpoint, let k be the number of challenge
frame bytes visible at the stop, from 0 through 36. The visible bytes
are uniquely determined by k and the first max(0, k − 4) bytes of the
successful fill. Conversely the visible frame prefix determines both
of those values. Verus checks both directions and verifies that reconstructing
this field preserves every decision on it and the rest of the observation.
That rest includes partial-call boundaries, exact timestamps, the state
of other endpoints, the addressed transcript and any subsequent events.
Thus the prefix audit needs no independent model for the encoder and
need not predict unused draw bytes just to reconstruct this field.
A later event that exposes such bytes must still be represented there.
[Stopped challenge proof](public_notification_path.rs)

The ten fixed-input and six early-cutoff archived frame files all start
with the same length header. The 32-byte payload is distinct within each
profile across these files. Those observations and the common resolver
code supply no numerical bound on the joint law of reached fills, stops,
I/O counts, failures and timing. The kernel random source and the
role-specific launch context remain relevant. If the observer sees an
attempted send buffer before any bytes are accepted, the observer also
needs that entire offered buffer at that point.

## Relaxation 47. Derive every attempted challenge write

For a host that sees the user buffer on entry to each challenge write,
the send history has a different disclosure point from the peer stream.
Before the first body-write entry, all offered buffers are suffixes of the
public four-byte header. At that entry the host sees the entire 32-byte
draw, including when the call is pending or ultimately delivers zero
bytes. After a positive short return, the next attempt offers the
remaining suffix. An interrupt leaves the cursor in place. Zero progress
or a terminal error closes the challenge writer.

For a common legal sequence of entries and returns, Verus proves that
the two lists of supplied buffers agree exactly when no body entry has
occurred or the two draws agree. This includes a stop between header
completion and body entry. Consequently a conditional continuation
certificate can derive all repeated challenge arguments from the draw
and the call history. Counts, errors, timestamps, any observable addresses
and interleavings still belong to that history. The theorem concerns
these sends; an observer of an earlier entropy fill can see the draw sooner.
[Stopped-write theorem](public_notification_path.rs) · [Native branches](check_preloaded_input.py)

The local TCP control exercised seven return patterns in each role on
each of the two pinned clients, for 28 executions. The peer half-closed
its write side and supplied no offer. On an interrupted header or body
call the retry supplied identical bytes. On a zero or broken-pipe body
return the peer saw only the header, while the tracing observer saw the
entire draw. A synthetic positive return of seven caused a retry with
exactly the final 25 bytes. The injected syscall itself sent no bytes.
These controls establish behavior on the exercised paths. The incidence
of interruptions, stop decisions and timings in deployment remains open.
Run `python3 -B check_challenge_writes.py CLIENT POLICY` on Linux with
strace and either pinned ELF. [Loopback controls](check_challenge_writes.py)

## Relaxation 48. Derive the client's offer read sizes

In the fixed-input and early-cutoff clients, the next receive demand
during offer framing is a deterministic function of prior receive
outcomes. The client first requests the missing part of a four-byte
big-endian length. Once complete, lengths 1 through 16,560 start a body
read. A zero or oversized length ends framing. For a body of length n
with k bytes received, the next demand is n − k. An interrupt preserves
the cursor, a zero return ends the read, and consuming the final byte
hands the body to the next processing stage. Framing acceptance alone
does not authenticate the offer.

Verus checks the native unsigned length comparison for every 32-bit
header value. For two executions with equal header returns, equal body
return counts and matching interrupt or failure outcomes, the entire
sequence of demands agrees, including the demand at the stop. Zero in
this projection denotes the end of framing. A continuation certificate
can reconstruct this field from the public return history. The full view
retains body contents, exact error codes, buffer addresses and timing
where observable, as well as subsequent verification and delivery.
An unequal certificate length can change the first body demand.
[Stopped demand theorem](public_notification_path.rs) · [Native read loops](check_preloaded_input.py)

Eight loopback cases in each role on each ELF checked partial header EOF,
header and body interrupts, short body EOF, zero and oversized lengths,
the largest framed length, and completion of a one-byte invalid offer.
The peer supplied no signed offer. The tracing observer checked every
receive demand against earlier returns. These controls measure behavior
on those paths; the original execution probabilities still need evidence.
Run `python3 -B check_offer_reads.py CLIENT POLICY` on Linux with strace.
[Loopback controls](check_offer_reads.py)

## Relaxation 49. Derive the initial offer validation branches

For a completed offer body the decoder first checks its size, then the
four magic bytes in order, then the encoded evidence length against the
body length. On both pinned ELFs, rejection returns before copying the
public key and deployment fields. Verus checks the unsigned machine
range comparisons and the equivalence of reaching the copy branch to the
boundary library's offer validity predicate. Bodies with the same size,
magic and evidence-length field take the same initial branch, even when
their public key, evidence and other fields differ. For an out-of-range
size the initial branch depends on size alone.

Following a successful decode, each application limit must be in
[1, 61440]. The client hashes the pinned 106-byte configuration preimage
and compares the result with the configuration digest carried by the offer.
The preimage comprises the V3 domain, the Noise suite and the two limits
in network order. Both binaries compare the digest from byte 0 through
byte 31, returning on the first mismatch. The comparison position is
therefore determined by public fields given the specified hash operation.
Verus proves that the first-difference index describes the matching
prefix and that reaching its end is equivalent to equal digests.
These checks derive comparison outcomes and their order. The full
history still includes the offer bytes, actual timing, stops, faults,
and subsequent cryptographic verification.
[Checked predicates](public_notification_path.rs) · [Pinned machine paths](check_preloaded_input.py)

Independent decoding and SHA-256 recomputation on the ten fixed-input
and six early-cutoff archives found limits of 1,052 request bytes and
16 response bytes and matching configuration digests throughout.
This is evidence for these recorded offers only. A correct format and
configuration digest permit the subsequent checks to run; authentication
also depends on the challenge binding, verified claims and policy.
[Approval path](../../tee/boundary/src/client.rs)

## Relaxation 50. Reconstruct the authenticated report binding from the wire

After successful approval, the signed 32-byte report binding is
determined by the public challenge and offer. Hash the deployment domain
followed by the 128 bytes at offer offsets [36,164). Then hash the binding
domain, Noise suite, 32-byte challenge, offered key at [4,36), and that
deployment hash, in that order. The two inputs have lengths 159 and 161
bytes. The native audits follow those two hash calls into evidence
verification on both pinned clients.

Verus composes the wire calculation with the boundary library's approval
postcondition and its Nitro claims adapter. Every accepted session has an
authenticated attestation result for the evidence suffix starting at byte
176, under the authority's trust root, with exactly the reconstructed
report data. The theorem uses the digest primitive specified for that
client. A simulator replaying an accepted prefix can derive this field
without predicting a separate private value. A matching field alone
cannot establish acceptance. The certificate, signature, verification
clock, policy, I/O and their observed timing still enter the experiment.
[Wire binding theorem](public_notification_path.rs) · [Native calls](check_preloaded_input.py)

The fixture checker verifies each archived offer at the recorded end of
its launch using the pinned verifier and policy. A separate parser extracts
the report data from the COSE payload, and Python hashes the public wire
fields for comparison. All ten fixed-input and six early-cutoff bindings
matched. Flipping the first challenge bit caused every original offer to
be rejected. Run `check_offer_binding.py EXPORTS VERIFIER` in the existing
Verus environment with the boundary export directory and pinned verifier.
[Fixture checker](check_offer_binding.py)

## Relaxation 51. Allow different verification clock readings

Given an authenticated Nitro document at one whole-second clock reading,
the same attestation result satisfies the authentication predicate at
every reading in a window determined by that document. Intersect
the freshness interval of the signed timestamp with the validity periods
of the signing leaf and every certificate in the pinned chain, including
the root. The freshness check permits a document up to 30 seconds ahead of
the verifier or 300 seconds behind it, using the original millisecond
timestamp. It also checks the unsigned multiplication bound. Verus ties
the timestamp and certificate profiles to the original envelope and
proves that any reading between two included endpoints is also included.
The original verification witness supplies the same key, signatures,
claims, measurement and report data throughout the window.
[Clock-window theorem](public_notification_path.rs)

For each of the 16 archived handshakes, the pinned verifier accepted
every whole second from three seconds before the signed timestamp's
whole second through 300 seconds after it. That is 304 readings per
offer, or 4,864 successful in-window replays. At each reading the
receipt differed from its launch-end replay only in the recorded
verification time. The immediately preceding and following seconds
were rejected for every offer. Relative to each archive's launch end,
the common accepted offsets were −4 to +91 seconds for the ten
fixed-input offers and −5 to +91 for the six early-cutoff offers.
These offsets describe the archives. Future offers need their own
signed timestamp and chain validity periods.

Run `check_offer_binding.py EXPORTS VERIFIER --sweep` for the exhaustive
replay. The default tests the endpoints and adjacent rejections. Within
a certified window the two arms can justify the authentication predicate
at different readings. Any observer-visible clock sample, execution
delay, resource failure or later handshake decision still needs its
own place in the joint history. The theorem preserves a successful
authentication witness; the executable sweep checks actual verdicts for
the recorded documents. [Clock and binding checker](check_offer_binding.py)

## Relaxation 52. Carry clock decisions through first-flight approval

For an accepted Nitro first flight, `approved_clock_window` retains a single
authority, attestation output, signed timestamp, and certificate path. At
every whole second in their common window, that output authenticates the
original evidence and its report data binds the original public challenge
and offer. The proof starts from the application's approval predicate,
so callers need no separate assumption that a chosen clock witness
corresponds to that handshake. [Application theorem](public_notification_path.rs)

For fixed parsed bytes, split the unsigned 64-bit seconds at the first
fresh second, the first stale second, the first second that overflows the
conversion to milliseconds, and the start and first excluded second of
each certificate's validity period. Within each resulting interval,
`clock_cell_decisions` proves that both readings give the same document
freshness decision and the same validity decision for each certificate.
The executable verifier checks freshness before calling the path verifier.
The path verifier checks the validity of every CA and the signing leaf
before returning a key. Thus a failed time gate rules out approval even
if an earlier operation can independently fail. Extending a representative's
successful verdict requires the same successful non-clock operations.
[Document verifier](../../tee/boundary/src/attestation_acceptance.rs) ·
[Path verifier](../../tee/boundary/src/attestation_path.rs)

The pinned offline verifier exercised both ends of all 224 intervals
across the 16 archived offers, including second zero and the largest
unsigned 64-bit second. All 416 out-of-window endpoint runs rejected
the offer. All 4,864 individually replayed in-window seconds produced
the expected receipt, including its supplied verification time. The
replay checks the verifier's rejection diagnostic to distinguish a
rejected offer from an invalid time argument. [Replay checker](check_offer_binding.py)

This discharges the clock comparison for the verdict given fixed parsed
fields and readings in the same interval. A deployment proof still needs
to account for the actual clock readings in each arm, any clock value
visible in the transcript, native failures, and the time at which the host
observes progress. The unconditional deployment advantage bound remains 1.

## Relaxation 53. Bound the client clock from a same-exchange receiver sample

Four archived exchanges retained a receiver realtime sample between two
monotonic reads. The serial relay recorded challenge forwarding before it
forwarded the offer to the client, and first-flight forwarding after the
client emitted the flight. These two relay events enclose the successful
verification read on that exchange. The relay took its offer timestamp
after sending the offer, so the client could already have sampled its clock
by then. [Relay capture](capture_mailbox_transport.py) · [Receiver sampling](notification_receiver.py)

Let the offset at each event be its realtime value minus its monotonic
coordinate in nanoseconds. For readings on the same monotonic timeline,
let Δ be the client offset at verification minus the receiver offset at
its later realtime sample. The observed brackets give the following
inclusive allowances. Each row guarantees the sampled whole Unix second
falls inside that offer's signed window if Δ lies in the stated range.

| Exchange | Earliest allowed Δ (ns) | Latest allowed Δ (ns) | Verification bracket width at Δ = 0 (ns) |
| --- | ---: | ---: | ---: |
| Preloaded input, cover | −3,666,809,201 | +300,272,781,249 | 60,409,549 |
| Preloaded input, genuine | −3,662,710,412 | +300,279,826,943 | 57,462,644 |
| Early cutoff, cover | −3,806,594,492 | +300,133,514,138 | 59,891,369 |
| Early cutoff, genuine | −3,092,496,406 | +300,849,178,105 | 58,325,488 |

The common allowance is **−3,092,496,406 through +300,133,514,138 ns**.
It quantifies how much offset disagreement the proof tolerates. The
archived samples do not measure the offset at the client read. Only
the two event offsets enter the theorem, so intermediate clock steps
and rate changes are permitted. The upper margin accounts for flooring
to whole seconds and excludes the first nanosecond of the following
second. The other twelve archives lack this receiver sample.
[Verified clock bracket](public_notification_path.rs) · [Fixture calculations](check_offer_binding.py)

This supplies the clock-window premise for authentication under the
stated offset allowance. The time an observer sees, native failures,
and the probability of exceeding the allowance in deployment still
enter the application proof.

## Relaxation 54. Observe the second consumed by attestation

A development capture can discharge the clock-offset premise for an
individual exchange. It places a Linux uprobe at the return instruction
of the pinned client's Nitro authority clock and records the option tag
and whole Unix second. The replay requires a single successful return
from the exchange's client PID and revalidates the original signed offer,
challenge, and policy at that second. The probe is an audit observation
additional to the application transcript. [Capture](capture_verification_second.py) ·
[Replay](check_offer_binding.py)

At source level, `verify_claims_observed` keeps the clock return in a
ghost variable. On every successful call, the returned claims map to
an attestation output authenticating the same bytes at that exact second,
and a signed validity window contains it. The checker erases the proof
statements and compares the entire remaining body with the production
Nitro claims adapter. Thus even an uninstrumented successful execution
has this source-level property. A caller predicting whether approval will
succeed still needs to account for failures. [Claims adapter](../../tee/boundary/src/nitro_client.rs)

For both pinned x86 clients, the checker follows the authority's
`SystemTime::now` and epoch subtraction, the caller's success branch and
stack argument, and the verifier's freshness comparison. The same argument
reaches the three native certificate-date comparisons. Verus proves that
the unsigned threshold, wrapped subtraction, and conditional selection in
the freshness block implement the source predicate for every pair of
64-bit timestamp and clock values. These instruction checks assume normal
execution, the linked ABI, and intact frames. [Clock arithmetic](public_notification_path.rs)

The receiver sample also gives a retrospective bound on the clock offset
change. If the observed whole second is S and the verification bracket
at zero offset change is [L,H] nanoseconds, the change is between
S × 10⁹ − H and (S + 1) × 10⁹ − 1 − L, inclusive. This calculation
requires a common monotonic timeline for the two brackets. The receipt
replay at S uses the direct observation alone.

Two fresh non-debug Nitro exchanges with the early-cutoff client recorded
exactly one successful clock return per client. The pinned verifier
accepted each signed offer at its own recorded second. Both runs delivered
`Прив`, verified the response receipt, reported readiness, exited
successfully, and restored the original huge-page reservation. Across the
18 archived offers, the exhaustive replay accepted all 5,472 in-window
seconds and rejected all 468 out-of-window endpoints.

| Exchange | Observed Unix second | Inferred offset change, inclusive (ns) |
| --- | ---: | ---: |
| [Genuine clock return](sampled-clock-accepted-genuine-fixture/verification-clock.trace) | 1,796,427,489 | −344,881,483 to +714,842,637 |
| [Cover clock return](sampled-clock-accepted-cover-fixture/verification-clock.trace) | 1,796,427,716 | −951,495,244 to +105,954,822 |

These two measurements discharge the offset premise for replaying their
receipts. The native proof applies to the stated clock decisions on both
pinned clients. Deployment-wide probabilities for clock failures, other
native failures, and observer-visible timing still require joint evidence.
The unconditional deployment advantage bound remains 1.

To record another exchange, wrap its existing launcher with
`python3 -B capture_verification_second.py CLIENT OUTPUT.trace -- COMMAND ARGS...`
from this proof directory. The launcher must execute the probed client
file. The recorder needs Linux tracefs access through noninteractive sudo
and removes its dedicated probe and trace instance on normal completion.

## Relaxation 55. Combine approval failures with the same wire result

For a connection that reads a complete offer and then returns from approval
with a rejection, the outgoing byte history extends by exactly the framed
32-byte challenge. The incoming history extends by exactly the framed offer.
The connection returns the protocol error and makes zero first-flight write
attempts. This covers a missing authority clock value, rejected evidence,
policy rejection, and failure to build or initiate Noise. A failed Noise
initiation may already have modified its local first-flight buffer. The wire
result still holds. Approval success, conversely, is exactly the case in
which the connection records a second emission attempt, including a partial
or failed write. Early stops during challenge writing or offer reading have
their own histories. [Connection and approval proof](check_approval_cut.py)

The checker inserts ghost observations in copies of the current production
approval and connection functions, verifies the entire boundary crate, and
compares both executable bodies after erasure. For both pinned clients the
native checks follow the missing clock return and the attestation error to
the same absent-claims marker, and follow that marker to the caller's
approval failure branch. Loopback tests sent four complete offers derived
from an archived signed offer, changing the magic, request limit,
configuration digest, or COSE header. Both roles in both clients consumed
every supplied byte and returned only the framed challenge in all 16 cases.
[Clock return](capture_verification_second.py) · [Caller](check_preloaded_input.py) ·
[Transport tests](check_offer_reads.py)

At the same public history, let p and q be the two rejection probabilities
for runs reaching the approval decision. Let R and A bound the difference
in the observer's conditional test probabilities on rejection and approval,
respectively. These conditional tests include all remaining observations,
including exact timing, close behavior and further host actions. The
application proof bounds the difference in overall test probabilities by

```text
|p − q| + min(p,q) R + min(1 − p,1 − q) A.
```

The hidden rejection causes may have different frequencies in the two
arms. For identical incoming and outgoing byte histories, the byte content
contributes zero conditional difference on rejection. If a host observes a
difference in time or other metadata on those same paths, R must account
for it. A branch of zero mass in either arm needs no comparison of its
conditional laws. Deployment-wide values for p, q, R, and A remain open.
[Approval decision bound](public_notification_path.rs)

## Relaxation 56. Determine approval failures from the public offer

For a complete offer and the agreed client policy, the public bytes determine
four sufficient conditions for rejection. The first three also identify
exactly where the approval routine stops.

| Public condition, in execution order | Consequence |
| --- | --- |
| Invalid offer encoding | The decoder rejects before evidence verification. |
| Valid encoding with either application limit outside 1 through 61,440 | The limit check rejects before evidence verification. |
| Valid encoding and limits with a configuration digest different from the digest computed from those limits | The configuration check rejects before evidence verification. |
| A deployment field differs from the expected executable, model, tokenizer, or configuration identity | Every returning approval attempt rejects. Evidence verification may also fail before policy comparison. |

The proof carries the actual offer read by the connection in erased state.
For each publicly forced rejection it proves a protocol error, exactly one
emission attempt, an outgoing extension equal to the framed challenge, and
an incoming extension equal to that same framed offer. Passing the first
three checks takes a returning approval attempt through the evidence call.
Its outcome can still depend on attestation, policy, and Noise. The staged
proof checks the 106-byte configuration encoder used in both pinned V3
builds, including the hidden-v3 domain and the two network-order limits.
[Public predicates](approval_public_offer.rs) · [Connection theorem](public_offer_connection.rs) · [Executable proof](check_approval_cut.py)

At a matched history with a publicly forced rejection and a completed
approval decision in both arms, the preceding bound specializes to p = q = 1.
Only the conditional cost R remains. Thus these offers need no empirical
approval-rate assumption. Timing and host stops before the decision remain
in scope. A host can also select offers that pass all four public checks,
so this specialization leaves the unconditional deployment bound at 1.

Across both roles and both pinned clients, twelve loopback runs with a bad
magic value, invalid limit, or changed configuration digest each recorded
zero verifier clock returns. Four controls with a malformed COSE header
each recorded one. Each run consumed the full offered frame and emitted
only its challenge. All 18 archived signed offers passed the public checks.
Replaying the same signed bytes, challenge and verification second with a
one-bit change in the expected model identity rejected all 18.
[Native checks](check_offer_reads.py) · [Signed replays](check_offer_binding.py)

Run `check_approval_cut.py` with the repository Verus environment for the
boundary theorem. Run `check_offer_reads.py CLIENT POLICY --clock-calls`
on a Linux host with tracefs access to repeat the clock observations for
one pinned client.

## Relaxation 57. Determine rejection from public Nitro evidence

After reading a complete public offer, the simulator can check three
properties of its evidence using only the bytes. The evidence must have
a decodable COSE envelope, its payload must parse as a Nitro attestation
document, and both halves of its 96-byte signature must encode P-384
scalars between 1 and the group order minus one. The checker proves that
every valid envelope layout selects the same payload. Any authenticated
claims returned by the Nitro adapter require all three properties.
[Verified public classifier](public_nitro_structure.rs)

If any check fails, a returning connection that read the offer consumes
exactly its frame, emits only its framed challenge, and reports a protocol
error. If the encoding, limits, and configuration passed, rejection occurs
at evidence verification. This holds for every authority clock outcome.
The public checker is a proof aid and adds no work or disclosure to the
deployed client. Passing it still leaves freshness, certificate and
signature verification, policy, and handshake outcomes open.
[Connection theorem](public_offer_connection.rs)

At a matched history with such an offer and a completed approval decision
in both arms, the rejection probabilities in the approval bound are both
one. The approval outcome contributes zero distinguishing advantage. The
remaining term is the difference in conditional host observations on the
rejection branch, including exact timing. Stops before the decision and
the host's choice of other offers remain in scope. The unconditional
deployment advantage bound remains 1.
[Approval bound](public_notification_path.rs)

The pinned verifier accepted the 18 archived signed offers at their replay
times. With the same policy, nonce, and second it rejected each offer after
independently replacing the COSE header, setting the service payload header
to an empty map, zeroing the first scalar, or setting the second scalar
above the group order. These 72 checks exercise concrete records across the three archived
profiles. [Replay](check_offer_binding.py)

## Relaxation 58. Determine rejection from a public channel binding mismatch

The client hashes the public deployment identity, then hashes the challenge,
responder key, and deployment digest with the channel-binding domain and Noise
protocol name. Approval requires this result to equal the report data carried
in the offered evidence. The public checker uses the same encoders and digest
primitive as the client. Its result requires neither the verifier clock nor a
certificate or signature verification call. [Public comparison](public_nitro_structure.rs)

The uniqueness argument covers both accepted outer-map encodings. The document
decoder proves that all parses agree on field keys and end offsets. The
document grammar excludes duplicate keys. Every candidate report-data field
has length 32, so its unique end offset determines its exact original bytes.
Combined with uniqueness of the COSE payload boundaries, this gives the
public reader and every successful Nitro verification the same report data.
[Document proof](public_report_data.rs)

On a complete, validly encoded offer with missing or mismatched report data,
a returning connection rejects before building the Noise initiator. The only
outgoing frame is the challenge and the only incoming frame is the offer.
Evidence verification can itself fail before policy checks the binding.
This conclusion applies whenever the *computed digests differ*, including
when the original signed evidence is replayed under another challenge or
key. It needs no assumption about SHA-256 collision probability.
[Connection theorem](public_offer_connection.rs)

At the same public history with a completed decision in both experiments,
these offers have rejection probabilities p = q = 1. The approval outcome
therefore costs zero in the application bound. Conditional rejection timing,
earlier stops, and decisions on offers carrying the expected binding remain
in scope. The unconditional deployment bound remains 1.
[Approval bound](public_notification_path.rs)

For all 18 archived offers the public digest matched the extracted report
data and the verifier accepted the original. Replaying at the same time
and policy with one changed challenge bit, then separately with one changed
responder-key bit, produced 36 unequal digests and 36 rejections. Both
changes preserve every byte of the signed evidence. [Signed replays](check_offer_binding.py)

## Relaxation 59. Determine the complete Nitro policy verdict from public inputs

Given a decoded public offer, the actual challenge, and the expected policy,
the simulator can compute the verdict the allowlist check will return **if
evidence authentication reaches it**. This covers offers with the expected
channel binding and deployment identity. The checker recovers PCR0, PCR1,
and PCR2 from the original COSE payload, hashes the same 169-byte measurement
preimage as the Nitro verifier, and supplies the adapter's fixed platform,
debug, boundary, and TCB claims to the production policy check. It uses the
authority's measurement digest and the initiator's channel-binding digest
under their respective existing contracts. It reads no verifier clock and
requires no additional disclosure. [Public checker](public_nitro_structure.rs)

Every valid parse agrees on the location of the PCR map. Its header fixes the
number of entries, and each entry's definite headers fix its index, span, and
successor. The grammar excludes repeated PCR indices. This pins the original
48 bytes of each selected register, including when the map stores them out of
index order. The proof then binds the resulting digest to every authenticated
candidate for the offer. [PCR proof](public_pcr_fields.rs)

| Public verdict | Consequence on a returning connection that read the offer |
| --- | --- |
| Reject | The connection reports a protocol error before building the Noise initiator. Its only outgoing frame is the challenge and its only incoming frame is the offer. |
| Pass | Policy rejection is impossible. A connection that reaches the policy check advances to the Noise builder. Earlier validation and subsequent Noise operations can still fail. |

At a matched public history, the policy verdict itself contributes zero
distinguishing advantage on paths reaching that check in both arms. For a
public rejection and completed approval decisions, the approval bound again
has p = q = 1. For a public pass the remaining approval-rate terms arise
from earlier validation and Noise. Exact host timing, stops, and the
probability of reaching the check remain in scope, so the deployment-wide
worst-case bound remains 1.
[Connection proof](public_offer_connection.rs) · [Approval bound](public_notification_path.rs)

All 18 archived signed offers supplied the three registers in the expected
policy and passed the pinned verifier. Changing one bit of the expected
PCR0, PCR1, or PCR2 independently changed the computed measurement in each
case and produced 54 rejections with the signed offer, nonce, and clock
held fixed. [Replay](check_offer_binding.py)

## Relaxation 60. Bound rejection using the pinned root and a clock bracket

The public evidence fixes the service timestamp, leaf DER, and the entire
ordered bundle of CA certificates. The document grammar fixes each field's
start and its type and excludes duplicate keys. In the bundle, each
definite byte-string header determines the start and end of the next
certificate. Consequently every accepting parse supplies exactly the same
bytes to the path verifier. [Path input proof](public_path_inputs.rs)

Given an inclusive bracket of possible verifier seconds, the public checker
answers whether the first certificate equals the client's pinned root and
any second in the bracket can satisfy document freshness. It tests the later
of the bracket start and the first second permitted by the signed timestamp.
The verified calculation handles fractional seconds, reversed brackets and
the unsigned seconds-to-milliseconds limit. A negative answer rules out
authentication for every reading in the bracket. A missing clock reading
also rejects. The clock recorded in the proof comes from the single actual
authority call. It stays in erased proof state. A finite bracket used for a
deployment conclusion still needs evidence that it covers that reading.
[Clock and trust checker](public_trust_clock.rs)

Using the full unsigned clock range requires no clock enclosure. In
particular, an offer with a different first certificate forces protocol
rejection in every returning connection that read it, with just the
challenge sent and the offer received. A positive answer leaves certificate
validity periods, path constraints, signatures, native failures, and later
approval checks to be accounted for.
[Connection theorem](public_offer_connection.rs)

A lower bound on the probability of reaching a forced rejection can also
be used directly. At a common history let the two arms assign at least
*a* and *b* mass to the chosen class of forced rejections. If the
conditional difference for any host test within that class is at most
*R*, the advantage at that history is at most
**1 − min(a, b)(1 − R)**. Other paths can have arbitrary behavior.
The proof gives conditional test probabilities that attain this expression
when the two floors are reached, so a smaller general bound needs more
information about the arms. The
conditional cost includes exact timing and later host observations. These
are probability bounds for the actual arms, so archive counts alone supply
neither a positive mass floor against every host nor a value for *R*.
The deployment-wide bound remains 1.
[Mass bound](public_notification_path.rs)

Across the 18 signed offers, a one-bit change to the embedded root at a
fresh reading produced 18 root rejections. A stale reading with the
original root and a too-early reading with the changed root produced 36
freshness rejections. The boundary replay used primitives that panic on
any cryptographic call. The pinned verifier independently rejected all 54
records at those readings. [Archived replays](check_offer_binding.py)

## Relaxation 61. Determine the complete certificate clock window

The public clock checker now decides whether **one whole second** can meet
all the time checks in the Nitro evidence verifier. It intersects the clock
bracket with the inclusive validity periods of the leaf and every certificate
in the ordered CA bundle, verifies root equality, and tests service timestamp
freshness in the resulting intersection. It uses the original DER bytes and
the verifier's existing UTC and GeneralizedTime readers. The new proof shows
that these readers recover the unique period for every encoding permitted by
the checked grammar, including its calendar and epoch-conversion rules.
[DER date proof](public_certificate_dates.rs) · [Interval checker](public_trust_clock.rs)

An empty intersection rules out authentication, even when each certificate's
period separately overlaps the freshness window. With the full unsigned
clock range this rejection requires no assumption about the host clock.
With a narrower bracket the conclusion holds when the actual reading lies
inside it. On a returning connection that consumed such an impossible offer,
the proof gives a protocol error, one challenge frame sent, and one offer
frame received. A positive result establishes time compatibility only.
Certificate usage, chain links, signatures, native failures, and subsequent
protocol steps still affect acceptance. [Connection proof](public_offer_connection.rs)

These rejections enlarge the class in the preceding mass bound. A host may
choose offers with mutually compatible dates, so the unconditional
deployment bound remains 1. The checker is offline and adds no host
observation or delay to the production client.

The native regression runs the verified checker on all 18 archived offers.
Freshness alone allowed 330 whole seconds per offer. Including the
certificate dates reduced that to 304, ruling out 26 additional seconds
on each original. The checker and pinned verifier agreed on all 5,472
in-window single-second replays. The checker also exercised brackets on
both sides and reversed brackets. It varies one certificate position at a time, including
the root with a corresponding test anchor, to check an inclusive singleton
period and a period disjoint from freshness. It also pins an intermediate
and the leaf to adjacent seconds in the original window and checks rejection
across the full clock range. These modified records exercise the clock
predicate independently of signature verification.
[Regression vectors](certificate_clock_vectors.rs)

## Relaxation 62. Determine issuer-name mismatches before authentication

The public checker follows the CA bundle in the order supplied and then
checks the edge from the last CA to the signing leaf. At each edge the
parent's subject must equal the child's issuer byte for byte, including
the DER tag and length. Both name fields on every certificate must be
nonempty. The checked DER decoder fixes their original spans, and every
successful authentication witness satisfies every one of these comparisons.
The pinned root check remains separate. [Issuer-name proof](public_chain_names.rs)

A single mismatched edge forces a returning connection that read the offer
to reject at or before evidence verification, even when the clock window,
deployment policy, and channel binding all match. The proof needs no clock
reading or signature outcome for that conclusion. Only the framed challenge
is sent and the framed offer consumed. [Connection theorem](public_offer_connection.rs)

Across the 18 archived offers, the native regression changes each child
issuer and each parent subject independently, then changes both ends of an
edge together to restore equality. It also checks the two endpoint fields
that participate in no edge comparison. These controls isolate the name
predicate from the signature and root checks. The pinned verifier separately
replays each child-issuer mismatch at the original policy and replay second.
[Name regression](certificate_clock_vectors.rs) · [Verifier replay](check_offer_binding.py)

These offers count toward the forced-rejection mass bound. A host can still
supply a chain with matching names, and exact rejection timing still matters.
The deployment-wide worst-case bound remains 1.

## Relaxation 63. Bind the public COSE signature check to the connection's authority

The public evidence fixes the exact leaf key used to check the COSE signature.
The key reader follows the checked certificate fields, verifies the serial
number and ECDSA-with-SHA-384 algorithm identifier, reads the P-384 public-key
encoding, and checks the coordinate ranges. Every CA certificate must pass
these checks as well. Invalid encodings force rejection for all authorities
and clock readings. Canonical coordinates alone leave curve membership and
the signature equation to the native primitive.
[Certificate key proof](public_certificate_key.rs)

For evidence that passes those checks, the offline verifier constructs the
original COSE Sig_structure from the protected header and payload, hashes
it with SHA-384, and checks the original 96-byte signature with the
extracted leaf key. The proof links those operands to every possible
authentication witness. A positive result establishes this one signature
check. A definite negative rules out authentication by the same authority
for every root and clock reading. If the hash call fails, the checker
reports an unavailable verdict. [COSE proof](public_leaf_signature.rs)

The connection theorem retains the authority's verification predicate from
the start of the actual call. A definite rejection under that predicate
forces a returning connection that read the offer to send only the framed
challenge and consume only the framed offer. Using a result obtained on a
separate machine requires a replay primitive that accepts these operands
whenever the live primitive could accept them. Native resource failures can affect that condition.
The proof adds no disclosure or work to the production client.
[Connection theorem](public_offer_connection.rs)

Across all 18 archives the operand regression checked the leaf key, COSE
preimage, digest forwarding, and original signature bytes. It exercised a
negative primitive verdict and an unavailable digest. At each of the 90
certificate positions it also tested an unsupported signature algorithm,
an invalid serial encoding, and an out-of-range point coordinate while
preserving the name comparisons. The pinned verifier accepted the original
signed offers and rejected all 18 one-bit signature changes at the same
policy, nonce, and clock. The changes retained in-range signature scalars.
[Operand regression](certificate_clock_vectors.rs) · [Pinned replay](check_offer_binding.py)

The forced-rejection mass bound applies to these additional paths. A host
can supply correctly signed evidence, and exact timing on rejection remains
observable. The deployment-wide worst-case bound remains 1.

## Relaxation 64. Determine rejection from any certificate link

For a bundle containing `n` authorities, the public checker can test each
of its `n` parent-to-child links. The final authority signs the separate
attestation leaf. The checker extracts the parent key, the child's original
DER-encoded TBSCertificate (including its tag and length), and the two
signature scalars. Verus proves that every authentication of these evidence
bytes requires the selected link to verify on precisely those operands.
An absent index or unavailable digest gives no verdict. A successful check
establishes only the selected link. [Certificate operands](public_certificate_signature.rs)
· [Link theorem](public_certificate_links.rs)

A definite negative under the connection's initial authority rules out
authentication for every trust root and verification second. A returning
client that read this offer therefore sends only the framed challenge and
consumes only the framed offer. To transfer a negative from a separate
replay authority, it suffices that replay would accept the selected
signature whenever the live authority would accept it on these operands.
The executable checker runs offline and adds no host disclosure.
[Connection theorem](public_offer_connection.rs)

The archive regression covers four links on each of 18 offers. For each
link the operand probe checks the original input, a changed signature
whose scalars remain in range, and an unavailable hash. An independent
X.509 reader and ECDSA verifier check the original and changed signatures
on the same child bytes and parent key. [Operand regression](certificate_clock_vectors.rs)
· [Cryptographic replay](check_offer_binding.py)

These negatives qualify for the existing forced-rejection mass bound.
To improve the bound numerically requires both a positive lower bound on
the probability of forced rejection in each experiment and a bound below
one on the conditional distinguishing advantage for the entire visible
rejection trace, including exact timing. A host can present a valid chain
on every execution. The deployment-wide worst-case bound remains 1.
[Application bound](public_notification_path.rs)

## Relaxation 65. Derive both handshake byte streams on the approved path

On a successful return from the pinned client connection, four values
determine the ordered bytes added to its two application streams. The
client sends the framed challenge followed by the framed first message
of the established Noise transcript. It receives the framed offer it
actually approved followed by the framed second message of that same
transcript. Each Noise message is exactly 48 bytes. Thus on a success
the client sends 88 bytes and receives the offer length plus 56 bytes,
including all four-byte length headers. A simulator that already matches
these four values jointly can reconstruct both stream increments.
[Connection theorem](public_offer_connection.rs)

The proof also covers a returning client whose approval succeeded but
whose connection subsequently failed. Its outgoing stream includes the
entire framed challenge followed by a prefix of the approved first flight.
As soon as the client consumes any subsequent input after the offer, the
entire 52-byte first flight must already have been sent. The additional
input satisfies the actual second-frame reader's contract, including short
headers, rejected lengths, and partial bodies. A completed frame carrying
1–47 bytes forces a protocol error. An empty suffix permits a failed
write or a read that consumed zero bytes. The checker tests that Verus
rejects the stronger claim that every approved write completes.
[Erasure and verification checks](check_approval_cut.py)

These results derive byte content and ordering at the client endpoint.
The deployment proof still needs a joint law for the offer and Noise
messages, I/O progress, exact times, stops, and the rest of the host
view. In particular, equal frame lengths alone give no lower bound on
the overlap of those observations. The unconditional advantage bound
remains 1.

## Relaxation 66. Derive the first Noise flight from the client's actual draw

Once approval reaches its first write, the native Noise NK schedule fixes the
entire 48-byte payload from the responder key in the offer, the binding
computed from the offer and challenge, and the ephemeral returned by the
client's successful draw. The proof follows the same accepted state that
the connection subsequently uses to finish. It proves equality to the
independent NK packet expression through the checked handshake transition.
The secret is an erased proof value. The client wire carries its 32-byte
public key followed by a 16-byte authentication tag.
[Noise origin](approved_noise_flight.rs) · [Connection](public_offer_connection.rs)

A returning client can expose any prefix of the 52-byte frame. If it writes
at most 36 bytes after the challenge, that increment is determined by the
write count and the corresponding prefix of the four-byte length header
and ephemeral public key. Even the shared secret and binding can differ
for this byte comparison. Beyond that point the visible tag bytes also
matter. For the complete flight, equal ephemeral public keys and equal
Diffie–Hellman results for the same responder key suffice when the bindings
agree and both runs implement the same primitive functions. This also
allows different raw draws. A native regression took all 32 raw encodings of
one clamped test scalar, ran the checked writer with the default resolver,
and compared all 48 bytes to an independent Snow handshake.
[Packet schedule](../../tee/boundary/src/noise_encoding.rs) · [Native regression](../../tee/tests/public_key_alias.rs)

A simulator can therefore generate this field using its own suitably coupled
draw. The joint law of the draw, public inputs, successful approval, write
progress, and the remaining observations still matters. The source proof
gives no probability for those events and no bound on exact host timing.
The unconditional deployment advantage bound remains 1.

## Relaxation 67. Determine the returning client's result after approval

After offer approval, a simulator can derive the connection result from the
bytes the client consumed after the offer, the approved responder key and
binding, and the client's Noise ephemeral. The byte count covers the
client endpoint through return. A peer can enqueue more data than the
client consumes. [Connection theorem](public_offer_connection.rs)

| Bytes consumed after the offer | Connection result |
| --- | --- |
| Fewer than four bytes, including zero | I/O error |
| Four-byte header declaring zero or more than 48 payload bytes | Protocol error |
| Valid length header followed by fewer payload bytes than declared | I/O error |
| Complete frame declaring 1–47 payload bytes | Protocol error |
| Complete frame declaring 48 payload bytes | Established exactly when the Noise check succeeds, otherwise protocol error |

The Noise check reconstructs the chaining key and transcript hash of the
client's first message. It processes the responder's 32-byte public key,
requires a successful nonzero Diffie–Hellman result, and opens the final
16 bytes as an authenticated empty payload. This uses the existing primitive
contracts for hashing, DH, and authenticated decryption, including their
failure results. The proof carries both success
and failure through the concrete reader, the transition to transport,
and the production connection return. The native reader accepted a
reference Snow responder's packet and rejected 48 trials that flipped one
bit in a different byte and all 48 strict prefixes.
[Noise proof](approved_noise_flight.rs) · [Native regression](../../tee/tests/public_key_alias.rs)

This removes a separate conditional probability for the connection result
once those inputs are matched. The result at return gives no distribution
for how many bytes get consumed, whether or when the call returns, or
the exact intervening host observations. The deployment-wide advantage
bound remains 1.

## Relaxation 68. Derive the first padded request from the established connection

For a client that establishes a session, the proof now carries the two
directional keys from its actual Noise handshake into the returned transport.
The derivation mixes the client's ephemeral secret with the approved static
public key and then with the ephemeral public key in the consumed reply.
The first output of the final HKDF split is the client send key. The second
is the client receive key. The binding and authentication tag still decide
whether the client reaches this point. The derivation uses the existing
Noise primitive contracts and needs no responder-side witness.
[Connection proof](public_offer_connection.rs) · [Key schedule](approved_noise_flight.rs)

Let Q be the approved request cap and B the body selected after the connection
returns. The inner record is a one-byte request tag, an eight-byte ID, and B.
The authenticated plaintext is its four-byte big-endian record length, the
record itself, and Q − |B| zero bytes. The contiguous writer seals these
bytes under the derived send key at nonce zero with empty associated data.
The complete framed request is Q + 33 bytes. A successful write emits it
in full, and an I/O error can expose a prefix, including the full frame on
a flush error. A protocol rejection emits zero bytes.
[Request encoder](request_encoding.rs) · [Contiguous writer](contiguous_request.rs)

The established channel starts with both directions unused. For |B| ≤ Q
and original, scratch, and wire buffers of Q + 9, Q + 13, and Q + 33 bytes,
respectively, request preparation must produce the frame. If any of those
size checks fails, the writer returns a protocol error before writing. This removes an
independent preparation-failure probability on that path. Allocation before
the call, the timing and length of partial writes, and caller stops still
need accounting. The native interoperability test used the derived keys to
send a padded request to a Snow responder and open its first response.
[Staged contracts](stage_request_keys.py) · [Native regression](../../tee/tests/public_key_alias.rs)

The simulator can compute its own ciphertext from its session inputs.
Comparing ciphertexts for different private bodies still requires a
cryptographic or distributional argument for the joint host view. The
unconditional deployment advantage bound remains 1.

## Relaxation 69. Determine receipt eligibility and local delivery

The request writer preserves the established client receive key and leaves
that direction unused. After a successful request write, the response reader
therefore uses the second key derived from the same handshake. Under the
existing primitive and byte-I/O contracts, the following conditions are
jointly necessary and sufficient for a returning reader to attempt a receipt.
Here R is the approved response cap. [Connection and reader theorem](public_offer_connection.rs)

- The wire buffer has R + 34 bytes, and the client consumes all of them.
  The four-byte outer length declares R + 30 ciphertext bytes.
- The scratch buffer has R + 14 bytes and the destination has at least
  R + 10 bytes.
- Opening the ciphertext under the receive key, at nonce zero with empty
  associated data, yields a correctly length-prefixed and zero-padded
  response record. Its type, request ID, status, and body length pass the
  existing record checks. A valid nonzero status has an empty body.

If any condition fails, the reader writes zero receipt bytes. Otherwise
it submits the framed SHA-256 digest of the response ciphertext and flushes
after a successful write. It returns the authenticated status and record
exactly when the write and flush both succeed. A failed write can expose
any prefix of the 36-byte receipt. A failed flush can leave all 36 bytes
visible while the client clears the destination and withholds the record.
These statements concern local delivery. The subsequent readiness latch
and public notification still have their own timing and stopping conditions.
[Staged delivery proof](stage_response_keys.py) · [Receipt writer](contiguous_receipt.rs)

The proof records the receipt writer's result in erased state, and the
checker compares the instrumented delivery bodies with their originals
after erasure. Of 18 archived offers, six exchanges contained a response
and receipt. For each of those six, the compiled cursor regression used
the archived bytes with each simulated read length from 0 through 50,
each failed write length from 0 through 36, and both flush outcomes after
a complete write. [Cursor regression](response_io_vectors.rs)

Receipt eligibility therefore needs no separate probability once the
handshake inputs, response bytes, buffer capacities, and read progress are
matched. The full host view still includes the write and flush outcomes,
exact times, and later release behavior. The unconditional deployment
advantage bound remains 1.

## Relaxation 70. Count locally accepted receipt bytes at a reached checkpoint

For the preloaded-input and early-cutoff client binaries, a returning response
reader delivers locally exactly when its socket has accepted all 36 bytes of
this response's authenticated receipt. Relaxation 69 allowed a transport to
fail its flush after accepting the whole frame. Both compiled TCP writers
return success directly on reaching byte 36. They have no subsequent flush
operation. The native check follows the linked send adapter and its result
classifier, and checks the cursor across bounded short writes, interruptions,
zero progress, and errors. It uses the ordinary local send contract that a
successful call accepts the reported prefix and an error accepts zero bytes.
[Native cursor check](check_canonical_io.py) · [Strict reader proof](public_offer_connection.rs)

At the first reached checkpoint for that epoch, after the worker returns,
the readiness bit is true exactly when all three facts hold:

- The local socket accepted 36 receipt bytes during this response read.
- The worker registered completion strictly before the cutoff.
- The checkpoint holds a pending genuine padded record.

Registration exactly at the cutoff misses. A consumed checkpoint emits
nothing on a later observation. The application checker imports the strict
reader proof and composes its executable return with the existing checkpoint
operation. Its negative controls change the byte count to 35 and admit
registration at the cutoff. [Checkpoint composition](receipt_transport_cut.rs)

The count concerns the local socket. Peer receipt, host-visible I/O times,
and the time between the last accepted byte and registration still require
separate evidence. The proof supplies no probability for these events.
The unconditional full-host distinguishing advantage bound remains 1.

## Relaxation 71. Eliminate receipt-registration timing on forced misses

On the enrolled serial collector path, the public grant callback returns before
the collector starts forwarding the response to the client. Even if the service
has already queued its whole response, the client still needs that response to
authenticate it, write its receipt, and register completion. This gives a lower
bound on registration from the existing public grant history.

| Public observation for this request | Consequence for registration |
| --- | --- |
| Request forwarded, grant callback pending | A clock sample taken before observing that pending prefix is a lower bound. |
| Delay announced | The announced wake target is also a lower bound. |
| Acceptance observed | The acceptance event's recorded time is a lower bound. |
| Terminal stop, short grant write, or grant write error | The collector never forwards this response. Registration is impossible. |

At a reached cutoff, a lower bound **equal to or later than the cutoff** forces
the readiness bit to zero. This includes observing a still-pending callback at
the cutoff. The proof distinguishes the time sampled for an acceptance event
from the later instant when the event becomes visible. A replay time or a clock
sample taken after copying a pending prefix cannot establish the same bound.
[Public-prefix calculation](public_grant.py) · [Collector order](capture_mailbox_transport.py)

Verus proves the consequence for the complete dispatcher view, including its
attempt and queue, with the other dispatcher inputs held fixed. The paired
application bound can erase registration on forced misses independently in
each arm before counting differences. The drivers may depend on the disclosed
bit, and the bound retains every remaining host observation in the comparison.
The theorem also establishes when the ordering information runs out. If the cutoff is reached, the record is timely,
and the lower bound is strictly before the cutoff, both a timely receipt and
an absent receipt remain consistent with the ordering information alone.
Changes to private work can still change dispatcher scheduling and other host
observations. The unconditional full-host advantage bound remains 1.
[Dispatcher proof](public_dispatcher.rs)

Four loopback controls held the grant callback open with the entire response
already queued upstream, using genuine and cover fixture bytes. Continuing
the grant delivered the response after the sampled cutoff. Stopping the grant
closed the stream without delivering a response byte. The four signed-offer
replays for the preloaded-input and early-cutoff builds all had an accepted
grant more than 207 seconds before the cutoff. For those positive runs the
grant observation alone cannot establish timely registration.
[Loopback controls](check_collector_receipt.py) · [Accepted replay](check_preloaded_input.py)

## Relaxation 72. Bound receipt registration by the client request thread's exit

For both pinned bounded-input clients, the scoped request thread calls the
protocol and closes the socket before reading the monotonic clock for
registration. Its strict deadline test guards the store into the local slot.
A peer can therefore observe EOF while the client thread can still be delayed
before the clock read. [Native checks](check_canonical_io.py)

An existing host task sample gives an upper bound if it identifies the same
live client and its sole request thread in the two active samples, then lists
only the same coordinator and notification thread after the receipt was
forwarded. The sampler enumerates the client's tasks and checks endpoint
liveness using process descriptors. The inference uses the enrolled
single-request thread structure and faithful enumeration of a continuously
live thread. Its conservative upper bound is the end of the late sample. The
separate inference subprocess's exit has no role in this calculation.
[Capture and replay](placed_notification_capture.py)

If that upper bound is strictly before cutoff, **every registration that
occurred was timely**. On a reached checkpoint the remaining conditions are
whether registration occurred and whether the matching genuine record was
ready. The proof allows rejection and errors before registration. Equality
at the cutoff is insufficient. The paired application theorem replaces a
successful registration timestamp with a fixed timely value independently
in each qualifying arm. The dispatcher produces the same view for every
opportunity, and other host observations continue to enter the advantage
bound. [Application proof](public_dispatcher.rs)

All twelve archived accepted runs across the two client hashes contain this
evidence. The late samples ended 1.661 to 2.068 seconds before their deadlines
(rounded). These are per-run bounds on the latest possible registration,
conditional on registration occurring. They neither measure the exact
socket-to-registration delay nor establish a distribution for future runs.
A deployment without these host task observations would need its own evidence
to use the upper bound. The unconditional full-host advantage bound remains 1.
[Fixture and negative controls](test_worker_exit.py)

## Relaxation 73. Derive the cover dispatcher's record readiness from its owner

On a reached query, the cover dispatcher can use the owner's frozen bit for
every send opportunity. The proof derives the record timestamp from the
owner's registered candidate. It requires the ticket received at the query
to equal the matching client's local receipt decision. It then proves equality
of the readiness disclosure, wake, send attempt and queue state for the same
dispatcher inputs. A positive decision followed by a successful join selects
the exact bytes held before the query. Subsequent candidate, retirement and ticket events cannot change that
selection. [Dispatcher composition](public_dispatcher.rs) · [Owner transitions](mailbox_owner.rs)

The executable slot now retains the first timely record and records its
timestamp only when registration succeeds. The single-reader event loop
already unregisters the mailbox after its first record. The slot enforces the
same rule if a caller retries, including preserving the original bytes when
the caller reuses a mutable buffer. Validation failure precedes registration.
The owner checks the record envelope and relies on its enrolled private worker
for record provenance. [Owner](trusted_mailbox_epoch.py) · [Slot controls](test_receipt_slot.py)

All six archived accepted cover runs for the two bounded-input client hashes
recorded owner registration **56.021 to 59.443 seconds before cutoff**. Each
recorded a positive ticket at the query and selected the record after a
successful join. Replay uses the owner's registration sample. The genuine
arm's shadow-worker sample alone cannot establish registration in the genuine
client. These are retrospective trusted observations. The simulator still
receives the existing readiness bit at its scheduled disclosure, and the
unconditional full-host advantage bound remains 1.
[Signed-epoch replay](check_trusted_mailbox_epoch.py)

## Relaxation 74. Derive the cover owner's ticket from the received stream prefix

For a reached query on the bounded cover client, the owner no longer needs
an independent assumption that the received ticket equals the local receipt
decision. The client sends two kinds of control cue, ASCII `P` and `A`, and
one binary cutoff ticket. On the dedicated client-to-owner stream, the only
accepted byte with value zero or one comes from the ticket write. The proof
uses the received prefix in order and allows a stop at every byte. The
owner's frozen bit, the dispatcher view for each opportunity, and selection
after join follow from the byte actually received.
[Stream proof and owner composition](public_dispatcher.rs)

For the preloaded-input and early-cutoff ELFs, the native check follows both
slot-take paths and the successful timer wait into the coordinator's one-byte
write. It checks the slot-presence comparison, the duplicated standard-input
descriptor, the two other cue values, and the subsequent one-byte read. The
client can reach its latch only after the write and read succeed and the
returned bit is at most the local ticket. That last comparison allows a
negative reply even when the ticket is positive.
[Native check](check_canonical_io.py)

The transport premise is a dedicated Unix stream socket pair for this epoch,
with the enrolled writers and ordinary ordered delivery of accepted bytes
in each direction. The owner reads one byte at a time. Preload bytes, prompt
approval and the owner's cutoff reply travel in the opposite direction.
Live socket controls covered both ticket values and EOF, each with an empty
or occupied owner slot, including coalesced admission and ticket bytes.
The proof assigns no probability to whether or when the query is reached.
The unconditional full-host advantage bound remains 1.
[Transport setup](trusted_mailbox_epoch.py) · [Socket controls](test_owner_ticket.py)

## Relaxation 75. Derive the genuine cutoff bit from the authenticated record

At a reached cutoff, the genuine worker contributes a positive bit exactly
when the local client has completed its 36-byte receipt, the authenticated
response has status Complete and a qualifying 16-byte body, and the worker
has registered the record strictly before the cutoff. Registration time is
the time read inside the protected critical section. An absent opportunity
or a registration at the cutoff gives a negative bit. The theorem uses the
existing local I/O contract under which the count of accepted receipt bytes
determines completion. [Receipt and cutoff proof](receipt_transport_cut.rs)

The strict reader carries the authenticated length through delivery. This
matters because a shorter record can have the same bytes after padding.
The qualifying bodies include the canonical padded application error and
the specified one- or two-token answers. A transport error status has an
empty body. The Qwen output theorem supplies qualification for a genuine
body, including the padded error case. [Reader](public_offer_connection.rs)
· [Qwen eligibility proof](readiness_checkpoint.rs)

For the same queue, clock observations, and dispatcher opportunity, using
the bit derived from the worker gives the same dispatcher view as using the
frozen slot. That view includes the wake, send attempt, and resulting queue.
In both the preloaded-input and early-cutoff client binaries the native check
follows the worker's status, length, and eligibility gates. It checks the
predicate over all 16-byte bodies and follows the coordinator's slot-presence
bit through the timer and clock gates to the latch instruction.
[Native check](check_canonical_io.py) · [Dispatcher view](public_dispatcher.rs)

This removes an independent assumption about classifying a delivered response.
The time the worker reaches the slot, the outcome of competing operations,
and the host-visible effects of scheduling and resource contention still
need a deployment argument or a bound. The unconditional full-host
advantage bound remains 1.

## Relaxation 76. Recover genuine registration from the receiver's positive byte

A receiver that attributes byte `01` to the genuine client in this epoch has
evidence that the worker registered a qualifying, locally delivered record
strictly before cutoff. The proof starts with the epoch's empty queue and
allows an adaptive sequence of queue operations, including foreign datagrams
with identical payloads, failed sends, and stops. It applies when the receiver
returns the enrolled dispatcher's byte. The source attribution, single
dispatcher, and its connection to the local slot are essential here.
[Receiver and registration proof](receipt_transport_cut.rs)

The public grant gives an inclusive lower bound. A sample showing that the
request thread exited gives an inclusive upper bound. At nanosecond resolution
the cutoff minus one is also an upper bound. Together these observations
establish that registration occurred inside the interval. An attributed
`00` also rules out a registration opportunity if independent evidence
establishes both a qualifying delivery and a worker exit before cutoff.
A missing notification alone permits either outcome.

All six archived accepted genuine runs across the two client hashes reported
an attributed `01`. Their task samples put the latest possible registration
between 1.661 and 2.068 seconds before cutoff (rounded). This inference becomes
available after the host receives the byte. It adds no checkpoint disclosure
and supplies no success probability for a new run. The unconditional full-host
advantage bound remains 1. [Replay](placed_notification_capture.py)
· [Fixture and attribution controls](test_worker_exit.py)

## Relaxation 77. Recover the cover receipt independently of the owner reply

An attributed `01` from the cover client's dispatcher establishes that its
local receipt was registered before cutoff. This inference holds for every
value of the byte supplied to the client. Its coordinator checks the returned
byte against the local ticket before latching. The proof follows an accepted
byte through the epoch's queue to the receiver, allowing foreign datagrams,
failed sends, and stops. Attributing the notification to this client and epoch
remains necessary. [Client and receiver proof](receipt_transport_cut.rs)

The owner's record can also be recovered under the enrolled ordered-stream
contract. Successful cover preparation reads the 65-byte preload and the
one-byte prompt approval. The next byte in that direction is the owner's
cutoff reply. A prefix ending at the approval leaves the cutoff read
incomplete. In the opposite direction the owner's first binary cue is the
local ticket. The owner's frozen reply equals that ticket conjoined with
the presence of its registered record. Consequently an attributed positive
notification on this path also establishes admission, publication, and a
16-byte owner record with the checked tag registered before cutoff. This
argument uses no independent record timestamp or claim about how long the
reply took to arrive. [Owner proof](public_dispatcher.rs) · [Transport](trusted_mailbox_epoch.py)

The binary check covers the exact preload and approval read sizes, the
successful approval path into request encoding, and the cutoff reply check
before latching in both enrolled binaries. All six archived accepted cover
runs had an attributed positive notification consistent with the recorded
owner decision. The request-thread samples put local receipt registration
at least 1.66 seconds before cutoff in each. These retrospective intervals
do not estimate the probability of a future registration or a successful
dispatch. The unconditional full-host bound remains 1.
[Native checks](check_canonical_io.py) · [Replay](placed_notification_capture.py)

## Relaxation 78. Bound the receiver byte from a signed probability difference

The bounded-Qwen application theorem can now credit pairs of complete
terminal histories using three quantities. Order each pair as the histories
for an attributed `00` and `01`. Let `a` and `b` be lower bounds on the two arms'
total probability in this pair. Let the interval `[l, u]` bound the genuine probability
of its `01` history minus the cover probability of that same history.
All four masses are unconditional joint probabilities for these exact
histories. The proof needs neither arm's individual positive-return rate,
a common scheduler, nor independence between the byte and timing.

The guaranteed common probability mass for this pair is

```text
max(0, min(a, b, a − u, b + l)).
```

Subtract the sum of these credits for disjoint pairs from one to bound the
advantage of every test in the finite stopped game. Complete histories keep
the host's exact clocks, failures, and private outputs available to the
environment. Unpaired histories may have arbitrary behavior and receive zero
credit in this calculation. With exact pair totals and feasible difference
endpoints, the proof constructs probabilities attaining the pair minimum.
Splitting on the byte loses no overlap when the same arm has at least as
much probability on both outcomes. [Application theorem](isolated_qwen.rs)
· [Overlap and sharpness proofs](read_risk.rs)

For illustration, if one pair carries at least 0.98 probability in each arm
and the absolute difference of its positive masses is at most 0.01, then
the full advantage is at most **0.03**, even if the remaining histories
are disjoint. These numerical premises are illustrative. The genuine and
cover registration results identify what a positive byte certifies within
each arm. They do not supply a probability for a new execution.

In the six archived accepted pairs used in Relaxations 76 and 77, all
twelve attributed bytes were positive. Subtracting the public gate
(deadline plus 100 ms) from the receiver's returned monotonic timestamp
gives six delays in each arm. The two sets have no value in common. Their empirical overlap on that projection is zero.
Pooling those runs solely by byte would discard an observation in scope.
The deployed full-host bound remains 1.

## Relaxation 79. Bound receiver disagreement across all retained histories

For the finite bounded-Qwen game, keep each complete stopped history and
pair the two possible values of a qualified notification where applicable.
Merge only the two byte labels of each pair. Return time, sender identity,
the earlier cutoff disclosure, host actions, and all other row fields remain
in the comparison. Retain every unpaired label individually, including
failures, unreturned calls and private outputs.

Choose one rule that predicts the byte from the retained history in both
arms. Let `D` be the total variation distance after merging, and let
`E_real` and `E_ideal` be the total probability of a wrong prediction in
each arm, summed over all paired histories. The full advantage is at most
`D + E_real + E_ideal`. A single aggregate error budget suffices even when
the error is concentrated at a particular time or on a particular input.
The theorem also gives the exact loss of overlap incurred by restoring the
byte. [Probability proof](read_risk.rs)

The application theorem derives **zero ideal error** when the wrong label
in each pair contradicts the cutoff bit remembered in that history. It checks
the actual bounded-Qwen simulator transition along every reachable branch of
the ideal tree, allowing adaptive stops. Zero-weight branches contribute no
probability. For those
pairs the bound becomes **D + E_real**. The initial latch is explicit and
can be empty. An absent notification stays absent. A wrong real byte still
counts even if it arrives at exactly the expected time.
[Application theorem](isolated_qwen.rs)

For example, `D ≤ 0.02` and a real disagreement probability of at most
`0.01` imply full advantage at most `0.03`. These premises can apply across
many exact timestamps. Neither is an estimate from the six archived pairs.
Matching the overall positive-return rate would be insufficient: a checked
two-time example has identical time and byte marginals, opposite byte
assignments at each time, and full advantage one. The unconditional deployment
bound remains 1.

## Relaxation 80. Replay the receiver byte in both bounded-Qwen worlds

In the modeled real client and the bounded-Qwen simulator, a qualified
receive returns the bit already disclosed at cutoff. Keep the cutoff
disclosure in the history and replace the optional receive value with a
presence flag. The application theorem proves that every adaptive full-game
test has exactly the same acceptance rate in each arm after this change of
representation. Thus its distinguishing advantage is the same. The replay
works at each step, so an environment can branch on a received zero, a
received one, or absence. The host reconstructs its inputs solely from its
public observations and signals. Private replies remain available to the
environment on the original schedule. [Application proof](isolated_qwen.rs)

The two worlds can use different public clock plans, private progress rules,
and execution trees. They start with the same remembered bit, which is empty
in a fresh epoch. The reconstruction preserves the full observation frame,
including the exact clock, all failures represented in that frame, and every
missing receive. It requires no table of terminal histories, no matching of
individual run times, and no estimate of a byte-error probability for the
modeled real client.

The dispatcher lemma checks the same replay rule at an attributed receiver
on the enrolled single-sender FIFO. The queue starts without an earlier
notification from this epoch, but may contain foreign traffic. After the
dispatcher's one opportunity, foreign arrivals, drains and stops can
interleave arbitrarily. A stopped send that already enqueued its packet can
still yield a qualified read. The proof retains the observed receive
presence and the existing raw frame in each case.
[Dispatcher-to-receiver proof](receipt_transport_cut.rs)

This removes the receiver-byte error term for those worlds. A deployment
claim still needs the original host observations to follow the enrolled
release and attribution semantics, and an advantage bound for the remaining
history, including scheduling and timing. The unconditional full-host bound
remains 1.

## Relaxation 81. Bound the number of positive read lengths that need separate values

For one fixed 16-byte application response body, at most **15 reads** need
a length value in addition to the request size and whether the read made
progress. This limit holds on each adaptive execution, including interrupted
ones. It places no limit on the number of reads, their timestamps, or the
number of zero returns.

Start with a public counter of 16 and subtract every returned count. On a
positive read, if either the request size or the remaining counter is one,
the return count must be one. In all other positive cases the history
records the excess over one. Zero returns are recorded explicitly. The
counter remains a sound upper bound before an offer, after close, and
across duplicate offers. Every read needing a separate amount decreases
the positive part of the counter minus one. Fifteen two-byte requests
that each receive one byte realize the limit. A final positive read can
then return only one byte. [Buffer invariant](isolated_counts.rs) ·
[Replay and per-execution bound](isolated_qwen.rs)

Both bounded-Qwen worlds preserve the exact acceptance rate of every
adaptive test under this representation. Every read carries its request
size and exact modeled return tick, including zero-byte reads. A step
without a read remains distinguishable. The host can reconstruct the full
row using public history alone. The environment also receives its original
private replies. The two arms may have different clock plans and execution
trees.

The result concerns the modeled one-shot body read interface. The 50-byte
authenticated wire frame and the 36-byte local receipt have their own
transport proofs. Read progress, exact timing, and the remaining length
choices can still differ between arms. Fifteen is a bound on the number
of such length fields per epoch. The unconditional full-host advantage
bound remains 1.

## Relaxation 82. Predict the read amounts for one 16-byte body online

The simulator can now generate the exact read amounts with a worst-case
match probability of at least **1/32,768**, conditional on matching the
rest of the execution. It draws 15 independent fair bits once per epoch.
On each modeled read it uses the current request size, the progress flag
and its own past predictions. The host can adapt its requests, pause or
stop after seeing any return. There is no bound on zero-byte reads.

With $b$ bytes left in the public budget, reserve
$C(b)=2^{\max(b-1,0)}$ tickets. A positive read of $k$ bytes has a
block of $C(b-k)$ tickets. These blocks fit inside the current block
even when all lengths from one through $b$ are possible. A shorter
request restricts the menu. A zero return preserves the block. Following
the actual positive lengths to any stopping point therefore leaves at
least $C(b)$ matching tickets out of the original 32,768. For example,
if three bytes were returned in total, at least 4,096 tickets reproduce
the entire history. A public decoder recovers the original receiver row
and exact read tick on every modeled real step.
[Application certificate and row decoder](read_length_forecast.rs)

For a finite, rationally weighted coupling of real and base-simulator
execution tapes with the correct marginals, let $m$ be the probability
that the base simulator matches the residual history along the real path.
This includes read presence, request, progress, exact timing, cutoff and
receive presence, private deliveries and stopping. The fresh ticket is
independent of the coupled tapes. Every adaptive test then has an absolute
acceptance gap at most **1 − m/32,768**. The weighted bound credits the
larger surviving block on each matching path. With perfect residual
matching the worst-case bound is 32,767/32,768. The deployment proof
still has to establish positive residual matching mass for all allowed
host strategies. Its unconditional advantage bound remains 1.
[Finite coupling and test bound](progress_forecast.rs)

An exhaustive check with maximum-size read requests and positive progress
until exhaustion reaches every ordered partition of 16 exactly once.
There are 32,768 such partitions, one for each subset of the 15 internal
byte boundaries. With no other information distinguishing these paths,
any predictor assigns some partition probability at most 1/32,768.
This is a limit for unrestricted length sequences. The deployed read
law could allow fewer sequences or give stronger conditional information.
[Exhaustive enumeration](test_read_length_forecast.py)

## Relaxation 83. Predict read progress and amounts together

The base simulator now needs only read presence, requested size and exact
return tick for the read interface. The new publisher generates both a
stall and a positive byte count from the same independent random ticket.
The host still sees every returned count, can adapt the next request and
can stop at any time. The public decoder recovers the same full real row
as in Relaxation 82. Private deliveries remain in the joint history.
[Application theorem and decoder](read_progress_forecast.rs)

Choose a public horizon $H$ before the experiment. Count only reads that
request at least one byte. Within the first $H$ such reads, the predictor
selects a return between zero and the smaller of the request and the
remaining byte budget. It predicts zero on all later reads. A path
qualifies if every positive return falls in the window. Arbitrarily many
later stalls, non-read events and zero-size requests are allowed. Every
finite execution qualifies for some horizon, but selecting the horizon
from the actual private execution would change the simulator.

There are $N=\binom{16+H}{H}$ initial tickets. With $b$ bytes and $s$
opportunities left at a stop, at least $\binom{b+s}{s}$ tickets reproduce
the complete history on a qualifying path whose other observations and
private deliveries match. This follows by summing the possible continuation
counts for the current read. A smaller request removes options, and each
surviving option keeps its block. With independent uniform tickets, if
$m_H$ is the joint probability of residual agreement and qualification
under a valid finite coupling, every adaptive test has advantage at most
$1-m_H/N$. This formula does not require every execution to qualify.
[Ticket count and weighted test inequality](progress_forecast.rs)

For $H=2$ the denominator is 153. If residual agreement and qualification
hold surely, the bound is 152/153. For $H=3$ the denominator is 969.
A deployment bound needs a lower bound on the joint mass for every
admissible host strategy with the chosen simulator. Neither the 16-byte
limit nor the example horizons establish such a lower bound.

A one-byte example explains the dependence on the horizon. Fix all
requests to one byte. The modeled buffer can stall on every read except
one selected index. Among $J$ opportunities this gives $J+1$ distinct
cumulative histories, including all stalls. If the other observations
give no information about that index, some history has prediction
probability at most $1/(J+1)$. Thus the byte limit alone cannot give a
uniform positive agreement floor for this blind prediction problem over
arbitrary read schedules. The full deployment advantage bound remains 1.
[Buffer witness and counting bound](read_progress_forecast.rs) ·
[Enumeration and adaptive host tests](test_read_progress_forecast.py)

## Relaxation 84. Use the existing cutoff to certify which read histories match

In a fresh modeled epoch, a **true cutoff certifies that the public reads
have already returned all 16 response-body bytes**. The byte buffer accepts
one offer. The application can acquire its local receipt only when that
buffer has drained. Closing early, retrying an offer or retiring cannot
create the missing receipt. The proof tracks cumulative bytes even across
close, where the buffer state itself forgets how many bytes were discarded.
The certificate uses the cutoff bit already visible to the host. It covers
a ready padded rejection or failure record on the same terms as an answer.

Two online simulators can use this fact. Each chooses its rule before the
experiment. The later cutoff certifies agreement retrospectively. Neither
publisher needs to know an upcoming cutoff value.

* **Exact counts from the public request sizes.** Always return the smaller
  of the request and the remaining byte budget. If a true cutoff occurs
  while the sum of request sizes, each capped at 16, is at most 16, then
  every earlier request had to take its full capped amount. Every later
  read must return zero. For example, requests of 5 and 11 can only return
  5 and 11 on a qualifying history. With requests of 5 and 12, returns of
  either (4,12) or (5,11) would drain the body, so the certificate stops
  crediting this history. If residual agreement and qualification have
  joint probability at least $m$ under a valid coupling, the application
  distinguishing advantage is at most **1 − m**.
* **Fewer guesses when request sizes leave slack.** Fix $H\ge1$ before the
  run. Forecast the first $H-1$ nonzero-size requests as in Relaxation 83.
  At the $H$th such request, return the smaller of the request and the
  remaining budget. Return zero afterward. A true cutoff observed at or
  before the $H$th such request, or afterward before another nonzero-size
  request, certifies this last prediction on a matched prefix. The
  denominator falls to $\binom{15+H}{H-1}$. If $m_H$ is the joint mass of
  these paths and residual agreement, the advantage is at most
  $1-m_H/\binom{15+H}{H-1}$. For two requests this gives **1 − m₂/17**.
  All 17 splits can occur for two full-size requests.

The comparison retains read presence, requested size, exact return ticks,
cutoff and receive presence, private deliveries and adaptive stops. A false
cutoff or an early stop can still have matching counts. The bounds above
credit only the stated sufficient events. The deployed transport and clock
laws still need a uniform lower bound on the relevant joint mass to improve
the unconditional full-host bound of 1.
[Receipt invariant and application theorems](read_progress_forecast.rs) ·
[Enumeration and boundary tests](test_read_progress_forecast.py)

## Relaxation 85. Allow spare requested bytes and credit stopped histories

Choose a public nonnegative integer $s$ before the epoch. The online
publisher draws a uniform ordering of 16 returned bytes and $s$ unused
byte positions. For a request of size $r$ it consumes up to $\min(r,16)$
remaining positions and returns the number of returned-byte positions in
that group. It returns zero after exhausting the ordering. It receives
the same remaining observations as in Relaxation 83, including the exact
read tick. The request and the ticket suffice to produce the count before
the host chooses its next action.

On an observed history, charge each read its capped request size minus
the actual return. Stop charging just **before the read that drains the
16-byte body**, or at the end of the history if the body never drains.
The draining read always takes all remaining bytes, even if the request
is oversized. A history admits a matching ticket **if and only if** the
total charge is at most $s$. This includes stops before any cutoff, false
cutoffs, partial reads and repeated zero returns. A true cutoff while
total capped requests are at most $16+s$ also certifies qualification
from the requests and the cutoff bit alone. The simulator is fixed in
advance and never receives the charge or the qualification decision.
[Support, cutoff certificate and application replay](read_slack_forecast.rs)

There are $N=\binom{16+s}{s}$ tickets. Let $m_s$ lower-bound the joint
probability of qualification and residual agreement under a coupling
with the correct tape marginals, uniformly over the allowed host
strategies. With a ticket independent of that coupling, the advantage
is at most **$1-m_s/N$**. For $s=0$ qualifying paths incur no read-count
loss at all. For $s=1$ the denominator is 17 regardless of the number of
host actions or the stopping time. A sequence of $16+s$ unit requests
can realize every ordering, giving $N$ different count histories even
if all other observations through the reads are identical. In that
case a predictor can assign some history probability at most $1/N$.
The deployment still lacks a uniform positive lower bound on the joint
mass. Its unconditional full-host bound remains 1.

For a given history the ticket probability can be larger. Partition the
ordering into the groups consumed by actual requests, with one unconsumed
suffix at a stop. For a group of $k$ positions with $g$ returned bytes,
there are $\binom{k}{g}$ choices. Multiplying across groups and including
the suffix counts every matching ticket. For requests of 5 and 12 bytes
with $s=1$, returns of (4,12) get 5/17 of the tickets and (5,11) get
12/17. If the host stops after the first read returns five, that stopped
history also gets 12/17. The same calculation applies on an adaptive
host's actual path because equal prefixes induce equal next actions.
[Executable predictor and ticket counter](read_slack_forecast.py) ·
[Enumeration and adaptive-stop checks](test_read_slack_forecast.py)

## Relaxation 86. Count every matching ticket in the application bound

For each pair of execution tapes, the application proof now computes the
exact probability that the online predictor reproduces the whole stopped
history. For a fixed slack allowance $s$, the denominator is
$N=\binom{16+s}{16}$. When the base simulator agrees on the remaining
observations and deliveries along the real path, the numerator is the
product below. Otherwise it is zero. This calculation applies to every
tape pair, including failed cutoffs and unequal tape lengths. An unused
suffix on either tape has no effect once the environment stops.

For each read, take $k$ positions from the remaining ticket, up to the
smaller of the request size and 16. If the read returns $g$ bytes, that
group contributes $\binom{k}{g}$. Remove $g$ returned positions and
$k-g$ unused positions from the remaining totals. An impossible count
gives zero. At a stop, multiply by the number of ways to arrange all
remaining positions. The proof counts the predictor's own tickets by
induction over each draw and then over the reads. It also proves the
converse direction of replay. A mismatch in an exact tick, an addressed
delivery, a count, or any other retained row field persists in the
joint history. [Counting and application replay](read_ticket_mass.rs)

Let $w_i$ be the nonnegative integer weight of tape pair $i$ in a
finite coupling with the prescribed marginals, and $C_i$ its computed
numerator. With positive total weight and an independent uniform ticket,
every test has absolute acceptance gap at most
$1-\sum_i w_i C_i/(N\sum_i w_i)$. The same formula applies to rational
weights after clearing denominators. The average is an exact history
agreement probability for that coupling. A particular test can agree on
different histories and have a smaller gap. The calculation dispenses with
a separately estimated qualifying-event probability when the coupled tape
law is supplied. [Weighted application bound](read_ticket_mass.rs)

For example, suppose the requests are 5 and 12, the body drains in those
reads, the remaining observations and deliveries agree, and $s=1$. If the
first return is four bytes, the numerator is 5. If it is five, the
numerator is 12. Even without their relative frequencies the advantage
bound for this case is at most **12/17**, compared with 16/17 from
crediting one ticket per history. Applying the calculation to a deployment
still requires evidence about the executed tape laws across allowed host
strategies. Its unconditional full-host bound remains 1.
[Executable counter](read_slack_forecast.py)

## Relaxation 87. Compute the exact gap from separate finite laws

For a fixed adaptive environment, host and slack setting, the evaluator
takes two independently specified inputs. The real input is the complete
finite distribution of stopped histories. The ideal input gives the base
functionality state, simulator state, coins and weight of each finite
tape. The read ticket is uniform and independent of that tape. The two
inputs can use different total weights.

For each distinct real history $h$, replay its prefix through the base
ideal machine on each tape. Check the environment's next signal, the
host action induced by the public prefix, the full residual observation
(including the read tick), and each private delivery. Check termination
at the same prefix. If the environment has stopped, unused tape coins
are harmless. Otherwise a continuing ideal tape rules out a history
that already ended. The exact read-ticket count supplies the remaining
factor for each compatible tape. Summing the weighted counts gives
$Q(h)$ after division by the ideal tape weight and ticket count. This
procedure needs neither the real worker's hidden coins nor a proposed
pairing of real and ideal tapes. [Transcript replay and marginal proof](read_history_law.rs)

If $P(h)$ denotes the real probability, the exact maximum gap over
terminal tests is $1-\sum_{h:P(h)>0}\min(P(h),Q(h))$. One attaining
test accepts precisely the named histories with $P(h)>Q(h)$. The
calculation visits only histories in the real support. Any remaining
ideal mass is already accounted for by its normalization. The theorem
retains every public row, addressed reply and stop in the modeled
history. [Exact advantage and attaining test](read_history_law.rs)

For the two requests of sizes 5 and 12 with one spare byte and fixed
matching residuals, let $p$ be the real probability of returns (4,12)
and $1-p$ that of (5,11). The ideal probabilities are 5/17 and 12/17.
The exact advantage is **$|p-5/17|$**. It is zero at $p=5/17$ and
7/34 at $p=1/2$. For $p=5/17$, even the exact paired-tape agreement
bound from Relaxation 86 leaves an upper bound of 120/289 for the
illustrated single ideal tape. Both marginal history distributions
nevertheless coincide. The tests also exercise missing private replies,
altered ticks, and ideal histories absent from the real support.
[Executable evaluator](read_history_law.py) · [Finite-law examples](test_read_history_law.py)

For an upper bound alone, complete tables are optional. For each named
full history, take the smaller of its certified lower probabilities in
the two arms. Their sum lower-bounds agreement under an optimal coupling,
so one minus the sum bounds every test gap. For example, a lower bound
of 1/2 on the real (4,12) history and 5/17 on that same complete ideal
history already give an upper bound of 12/17, with the other probabilities
unspecified. [Partial-law bound](read_history_law.rs)

These examples specify their probabilities. A finite deployment capture
alone does not establish them for every reachable history or every
adaptive strategy. A deployment bound still needs a justified law or
error envelope for both arms and coverage of allowed strategies. Its
unconditional full-host bound remains 1.

## Relaxation 88. Reduce strategy coverage to deterministic choices on real prefixes

Fix the base simulator, functionality and slack setting before selecting
a strategy. Let a finite random seed select the environment and
host policies for an epoch. Both arms draw the seed from the same law.
The test may use both the seed and the full stopped history. For each
positive-weight seed $i$, let $D_i$ be the exact gap from Relaxation 87
for its conditional execution laws. The exact maximum test gap for the
randomized strategy is **$\sum_i w_i D_i$**. Each seed can have different
tape distributions, actions, stops and terminal tests. The attaining test
applies the corresponding deterministic test after consulting the seed.
Zero-weight seeds need no evidence.

Consequently, an upper bound for every admissible deterministic strategy
covers all finite mixtures of those strategies. For a finite family the
worst mixture attains the largest individual gap by putting all weight on
that strategy. Retaining the seed matters. In the executable example a
fair seed selects one of two public clock ticks and the arms swap those
ticks. The tick histograms alone coincide. Given the seed, one test
distinguishes the arms with advantage 1. [Mixture proof](read_strategy_law.rs) ·
[Seed-aware examples](test_read_strategy_law.py)

For a fixed real world and exogenous execution laws, one deterministic
case can also represent policies with the following prefix agreement.
Along every history in the real support they issue the same command
(including the public signal) and the same host action at every proper
prefix. At each terminal prefix they make the same stop-or-continue
decision. Actions on other prefixes are unrestricted. Each real tape
then produces the same history under either policy. On every such
history the ideal transcript replay gives exactly the same probability,
and the ideal total weight is unchanged. The ideal distributions can
differ elsewhere and still have the same exact maximum test gap.

For example, if the only real first return is four, the host can change
its second request after a five-byte first return without changing this
gap. Changing the environment's stop decision after four can change it.
A real tape may end at that prefix while an ideal tape still has coins
available. [Prefix and terminal-stop proofs](read_strategy_law.rs) ·
[Executable evaluator](read_history_law.py)

These reductions still require coverage of the distinct choices on
reachable real prefixes and justified conditional execution laws.
The unconditional deployment bound remains 1.

## Relaxation 89. Derive real support from tapes and search finite policy menus

The fixed-policy evaluator now takes separately weighted finite execution
tapes for both arms. For each positive-weight real tape it runs the real
world from the specified initial state with the chosen adaptive environment
and host. It adds the tape's full weight to the resulting stopped history.
Different tapes reaching the same history contribute to one entry.
A zero-weight tape contributes no support. Verus proves that summing
these entries gives exactly the direct real acceptance count for **every**
terminal test, including the one that attains the maximum gap. This removes
the assumption that a separately supplied real transcript table is complete
and has the right weights. The tape weights themselves must still describe
the execution law. [Pushforward and application proof](read_tape_law.rs)

The policy equivalence theorem now compares two runs that each generate
their own real table. With the real world and both tape laws held fixed,
agreement of commands and host actions along the first policy's real
prefixes and agreement on terminal stop decisions imply equal gaps.
This conclusion requires no second support table or assumption of equal
real histories across the two policies.

The executable checker also accepts finite menus of commands and host
actions. It assigns a decision when evaluation first needs that policy
input, then reuses it wherever the same input recurs. The environment can
use the full prefix, including private deliveries. The host can use the
public prefix and the current signal. Checking the ideal probability of a
real history can also require the environment's stop decision at its end,
even when the real tape is exhausted. Each finite assignment tree covers
all completions of the policies under those menus. The search returns the
largest gap, the choices needed to reproduce it, and an attaining terminal
test. Search cost can be exponential in the number of policy inputs.
[Finite-menu evaluator](read_tape_law.py)

In a two-step model with two equally weighted tapes, the first private
delivery contains one bit. The host's second action chooses a bit. If it
matches the delivery, the real clock tick differs from the ideal tick.
With a single allowed continuation signal the
worst gap is **1/2**, including the option to stop. Allowing two continuation
signals lets the environment communicate its bit, and the worst gap becomes
**1**. Independent enumeration of the complete deterministic policy tables
gives both values and replay checks the returned witnesses. These are exact
results for the specified model. A full-host deployment claim still needs
justified tape laws and coverage of all admissible actions and horizons.
Its unconditional advantage bound remains 1. [Model and enumeration checks](test_read_tape_law.py)

## Relaxation 90. Bound finite continuations from the first d rounds

Choose a public analysis depth `d`. In each arm, record the first `d`
joint rounds (including their exact clock observations) and whether a further
round exists. A run can stop because the environment stops or its tape ends.
A run ending exactly at `d` counts as stopped. The continuation flag is a
function of the complete transcript used in the proof. It adds no message
to the protocol. Computing it requires the environment decision at the
boundary if another coin exists, but requires no later step or coin value.

For each distinct tagged prefix, take the smaller of its two probabilities,
normalizing each arm by its own total weight. Let `S` sum those minima for
stopped prefixes and `O` sum them for open prefixes. For any finite
continuation laws consistent with this prefix evidence, the total variation
distance between the **complete** joint histories satisfies

```
1 - S - O <= TV(full real law, full ideal law) <= 1 - S.
```

Projecting a complete transcript to its tagged prefix can only increase
overlap. Each stopped prefix already determines its complete transcript,
so its overlap survives every continuation. The interval width is exactly
`O`. Even frequent continuation causes no uncertainty when the arms have
disjoint open prefixes. With three quarters of the mass stopped in agreement
and one quarter on the same open prefix, the interval is [0, 1/4]. Identical
suffixes attain zero and disjoint suffixes attain 1/4 for this example.
[Formal application theorem](read_horizon.rs) · [Executable checks](test_read_horizon.py)

The theorem allows separately weighted finite real and ideal tape families
of arbitrary finite lengths, including different lengths within a family.
The evaluator counts ideal read tickets matching each positive real prefix.
For finite policy menus it maximizes the endpoints separately, preserving
adaptive environment and host choices. A deployment bound below one requires
justified stopped overlap uniformly over its admissible policies. A bounded
input alone supplies no such probability. Infinite executions and the
deployment's physical clock and observation laws remain open.
[Prefix and policy evaluator](read_tape_law.py)

## Relaxation 91. Credit agreement on executions that can continue forever

A public startup or checkpoint does not force a shared terminal observation.
If both arms always continue, the stopped overlap in relaxation 90 is zero
even when every round agrees. A different certificate can give a bound in
this case. It also applies to an exact clock whose distribution has no
atoms, so that any one timestamp has probability zero.

Fix an admissible adaptive environment and host. Construct a source of
paired executions with the correct real and ideal marginal observation
laws. Suppose that, on a measurable source event of probability `g`, the
two arms produce identical joint rounds at every index. Each index records
the signal, public observation (including the clock), and addressed private
deliveries, or absence if that run has stopped. For any measurable test of
the complete trace, the two acceptance probabilities differ by at most
**1 − g**. If the same lower bound on `g` holds for every admissible
strategy, it gives the same worst-case advantage bound. If a strategy
remembers random coins when it decides, condition on them or include them
in the observation.

The proof also permits a shared *part* of the execution laws. On the
certified event the test accepts exactly the same source outcomes in both
arms. Each arm can assign between zero and `1 − g` additional probability
to acceptance. This proves the bound without specifying how residual
executions pair up. The formal theorem states the two marginal inequalities
it uses for each test. Its coupling corollary derives them by splitting
each event under a single probability law. A witness for these inequalities
must apply to the original arms for every test in scope.

The application theorem constructs each indexed observation by running the
existing joint game on a finite prefix of that arm's coin source. The source
can end or continue indefinitely. At equal tape lengths the existing
first-difference theorem suffices to prove agreement on that prefix. At
unequal lengths, equal observed histories suffice, for example when the
environment already stopped. Equality at every index gives equality even
for tests of the infinite trace. This does not turn agreement at one checked
depth into a guarantee about later rounds. A deployment that exposes an
additional observation after infinitely many rounds would have to include
that observation in its trace. [Verus proof](read_trace_overlap.rs)

One way to justify the global probability uses countable additivity. Under
a single coupling with the correct marginals, let `D_n` be the measurable
event of a first difference by round `n`, counting unequal stopping as a
difference. These events increase, and their union contains exactly the
executions that ever differ. Hence the probability of ever differing is
the supremum of their probabilities. A uniform bound `Pr(D_n) ≤ ε` at
**every** depth implies full-trace advantage at most `ε`, including when
both arms continue forever. This measure-theoretic step is a mathematical
corollary. Verus checks the pathwise game and event-mass argument above.

For example, let both arms emit the same continuously sampled clock at
every round forever. Give the ideal arm an additional visible flag on a
branch of probability 1/100, with the flag always absent in the real arm.
Using the same clock source yields agreement with probability 99/100.
The event that the flag appears attains advantage 1/100, despite zero
stopped mass and zero probability for any particular clock value.
This example assumes the stated clock and flag laws. The current Qwen
deployment has no certified uniform agreement probability for its actual
timing and failure laws, so its unconditional bound remains 1.

A second route dispenses with a common randomness construction. Suppose
the deployment supplies countably additive real and ideal laws on traces,
the observer's events belong to the sigma-algebra generated by finite
prefix observations, and the advantage for every finite-prefix test at
every depth is at most the same `ε`. Then the full advantage is at most
`ε`. To see this, put `M = (P + Q)/2`. The events approximable arbitrarily
well in `M`-probability of symmetric difference by a finite-prefix event
form a sigma-algebra. Complements preserve the approximation error. For a
countable union, take a finite subunion with arbitrarily small remaining
mass by continuity from below, approximate its finitely many terms, and
use the largest of their prefix depths. This class contains the finite-prefix
events and therefore the whole observation sigma-algebra. Each arm's
approximation error is at most twice the error under `M`. Taking that
error to zero transfers the finite-prefix gap bound to each full test.
The approximation argument is mathematical. Verus checks the final
transfer inequality in `prefix_limit`. This route needs uniform evidence
at all depths, even when the input length is bounded.

## Relaxation 92. Remove the fixed slack assumption for read counts

For a single 16-byte epoch, a simulator can assign positive probability to
every legal sequence of read counts, even with arbitrarily late progress or
permanent stalls. It samples the number of bytes it will ever return,
uniformly from 0 through 16. Independently it samples a nonnegative slack
and a uniform layout of those bytes among byte and slack positions. On
each read it consumes as many positions as requested, capped at 16 and the
remaining deck size. It returns the number of byte positions consumed.
After exhaustion it always returns zero. The simulator samples its deck
before observing any requests. It reads no future cutoff, clock, or host
action. This is an alternative publisher for the same residual simulator.
Its sampling cost is part of the timing obligation if visible to the host.
[Online sampler](read_slack_forecast.py)

The slack law has full support. For slack `n`, put `l = floor(log2(n+1))`.
Level `l` has probability `2^(-l-1)` and the `2^l` values at that level
are equiprobable. Thus each legal initial deck has strictly positive
probability. For a finite path the formal construction chooses its total
returned bytes and prepends each read block to a matching suffix deck.
It proves existence of a matching deck starting from the Qwen application
and reuses the adaptive replay theorem for full joint histories. The
accounting invariant and agreement on residual observations and private
deliveries still enter the theorem. [Application theorem](read_slack_forecast.rs)

For an infinite path, at most 16 reads can return a positive count.
If one does, its last positive return occurs at a finite index. A layout
that spends all its bytes by that point reproduces every later zero,
including an infinite sequence of positive-size requests. If every read
stalls, choosing zero bytes suffices and has probability **1/17**. This
extension follows from the byte budget and exhaustion rule. Verus checks
the finite replay construction. It does not require one ticket drawn
after seeing the path: the independent sampler assigns mass to its witness.

The evaluator computes an explicit lower probability from the reads. It
ends the layout at the last positive read, immediately after its first
`got` positions, crediting every placement consistent with earlier blocks.
For example, a stalled one-byte request followed by a one-byte success
and then permanent stalls earns at least **1/272**. The chosen deck has one
byte and one slack position, with the byte last. Additional ways to match
a shorter stopped history can only increase its probability.
[Exact floor and exhaustive small cases](test_universal_read.py)

For a fixed strategy and a valid residual coupling independent of the deck,
the expected floor on the event of residual agreement lower-bounds full
agreement. This expectation is strictly positive whenever that event has
positive probability, since the floor is positive on every legal path.
For a claim over all strategies the infimum of these expectations can
still be zero. With one-byte requests, arbitrarily delaying a single
positive return gives infinitely many distinguishable patterns. No
predictor assigning a probability law to them has a uniform positive
floor. The deployment still needs evidence about residual timing and
failure laws and a quantitative restriction on the mass of difficult
patterns for a uniform advantage below one.

## Relaxation 93. Skip read positions ruled out by a public buffer phase

A public read can request bytes while the one-shot response body is still
waiting to be offered, or after the buffer has closed. Both return zero in
the modeled byte-backed application for every hidden grant. A simulator
that can recognize those phases can return zero immediately and keep its
random deck for later reads. The host still observes the original request,
exact return tick, and count. The environment receives the original
addressed deliveries. [Application replay and buffer-phase proof](read_public_capacity.rs)

The general rule computes an upper bound on this read's return count from
its own state, the host action and the current residual public observation.
It consumes at most that many positions in the predictor. For a fixed pair
of execution tapes, Verus proves full joint replay when the base residuals
match, the actual counts respect the caps, and the predictor draws a
matching deck. The same 16-byte accounting theorem constructs such a deck.
If a rule occasionally underestimates the count, the pure capped predictor
can give those paths zero credit. An independent fair choice at startup
between capped and unrestricted prediction gives at least the average of
the two floors on each residual-matching path. This preserves positive
support even for an inaccurate rule. [Sampler and scoring functions](read_slack_forecast.py)

For the buffer-phase rule, the sufficient visibility condition is that a
function of the host action and the existing public observation identifies
a body offer, a close, or neither. Under that condition the application
proof derives cap coverage at every step from the real byte buffer,
including hidden grant and clock perturbations. A duplicate offer has no
effect, and a later offer cannot reopen a closed buffer. This condition
concerns the 16-byte response body. The earlier attestation offer is a
different protocol event. The generic clock plan permits observations
that omit the body marker, so using this rule for a specific deployment
requires identifying an existing observation or action with these semantics.

For example, let a host issue any number of stalled one-byte requests
before the body offer. After the offer it gets one byte on its next
one-byte read, then the buffer closes. The pure capped publisher assigns
this pattern at least **1/34**, regardless of the number of pre-offer
stalls: it can choose one byte and zero slack. The fair mixture gives at
least **1/68**. For a fixed policy, the joint probability of residual
agreement on paths of this form multiplies these floors. Reads that stall
while the buffer is active still consume positions. A bound for all host
strategies still needs a uniform lower bound on the resulting agreement
mass in the two deployed execution laws.
[Executable cases](test_universal_read.py)

## Relaxation 94. Open the prediction window at a public predecessor

The predictor can start crediting reads at the **earliest public event
that permits a body offer** and leave the window open for the rest of
the epoch. This removes the need to observe the offer's exact instant
or any close. Before that event the read cap is zero. At the event
itself and afterward the cap is 16. Earlier activation is safe and can
spend extra prediction positions. The Qwen proof derives coverage for
arbitrary private read grants and ticks when every modeled offer sees
the public predicate true, starting from a waiting buffer. It composes
with the existing full joint-history replay theorem. A persistent
acceptance flag satisfies the required ordering even when many events
separate acceptance from the actual offer.
[Predecessor and application theorems](read_public_capacity.rs)

For the enrolled serial collector with its relay grant enabled there is a
concrete predecessor for **client-side wire response bytes**. The collector
forwards the request, runs the grant action, and only after it returns
normally begins reading and forwarding the response. The existing grant
tape appends acceptance before that normal return, and the simulator reads
the same append. While the decision is pending, even an entire response
queued upstream cannot have reached this client's response socket through
this collector. A stop or failed command ends the collector path. Once
acceptance is visible, the safe wire cap is the client's requested size.
Use the current grant view at the read return. A receive issued earlier
can block across acceptance and return positive bytes. The timestamp
recorded after response forwarding is too late to open the window safely.
[Serial forwarder](capture_mailbox_transport.py) · [Live cap](public_grant.py)

The loopback check queues the complete response during the host's decision.
It also pauses after the real grant command byte has reached its pipe and
before acceptance is appended. The receiver still has no response data at
that second cut and the public cap is zero. On release the client receives
the 50-byte frame. The stop branch receives EOF. The check uses archived
response bytes from both roles and retains the truncated-frame checks.
[Loopback regression](check_collector_receipt.py)

For a read-count profile in which this downstream channel supplies the
modeled 16-byte body, the grant cue gives the 1/34 example from relaxation
93 even with arbitrarily many pre-grant stalls, provided its one positive
read occurs on the first eligible one-byte request. The deployed native
reader consumes a **50-byte authenticated frame**. Applying the 16-byte
result to that endpoint still requires a refinement accounting for framing,
authentication, other observed reads, and their timing. The worker's
separate 16-byte Unix datagram uses a private endpoint; a relay grant
return does not certify its send or receipt time. The unconditional
deployment advantage bound remains 1.
[Native cursor regression](response_io_vectors.rs) · [Mailbox worker](../../examples/v3_mailbox_worker.rs)

## Relaxation 95. Derive the read buffer from the authenticated client return

For the genuine enrolled client with response capacity 16, the proof now
connects the 50-byte reader to the initial state of the application count
model. At the local registration opportunity the buffer has either the
exact 16 qualifying bytes or no body. It takes the bytes at offsets
14 through 29 of the **authenticated plaintext**. The four-byte plaintext
length prefix and ten-byte response header precede them. A short TCP
return cannot release a fragment of that plaintext. Multiple successful
short reads can still accumulate the entire 50-byte wire frame.

The application theorem calls the staged client reader and checks the
existing genuine registration predicate. Fewer than 50 wire bytes
consumed, fewer than 36 local receipt bytes accepted, or a missed
registration deadline each imply an absent body. A successful handoff
also requires a successful open under the established receive key, a
valid response for this request, status zero, a 26-byte decoded record,
and the existing V3 body eligibility check. An eligible padded V3
rejection can pass. The receipt rule uses the enrolled TCP writer's
completion-by-count contract and the local reader's return. A peer's
receipt timestamp cannot substitute for that return.
[Composed reader and count theorem](read_authenticated_body.rs)

At a common handoff boundary, a simulator can sample one independent fair
bit for body presence and start its counter at 16 or closed. The matching
choice reproduces every subsequent public read count in that epoch,
including zero returns, partial grants, close, and repeated offers. The
same choice works for every stopping depth. The proof allows the
environment and host to react to the full views available to them. It
carries other observations, exact times, and private deliveries through
a common driver. If the residual driver matches with probability at least
`m` along the real path and handoff history, the full-history match
probability is at least `m/2` under that coupling. When public evidence
already establishes absence, the closed counter matches on those paths
with certainty. The proof's choice of a fair bit requires no disclosure
of the actual registration result or knowledge of the plaintext by the
count predictor.

The 1/2 factor applies after the stated handoff, for the same effective
I/O operations in both arms. It supplies neither a distribution for
wire read returns and clock ticks nor a matching handoff time. Private
deliveries must still come from the authorized functionality. The cover
role's separate worker and the physical timing and failure laws still
need a uniform residual agreement bound. The unconditional deployment
advantage bound remains 1. [Native cursor checks](check_canonical_io.py) ·
[Existing genuine registration rule](receipt_transport_cut.rs)

## Relaxation 96. Use the disclosed cutoff bit for post-cutoff read counts

For a fresh released-record cursor at a common cutoff, the simulator can
initialize the counter from the existing one-bit disclosure. A true bit
selects 16 bytes and a false bit selects a closed cursor. The proof checks
this rule against both the genuine authenticated reader's registration and
the receipt-gated owner's actual checkpoint operation. On the owner path
a repeated observation of a consumed slot emits no bit and releases no
new record. On the genuine path the bit comes from the reached cutoff
view even if a later dispatcher attempt fails or never takes place.
[Composed cutoff and read-count theorems](read_after_cut.rs)

For subsequent adaptive reads of this fresh cursor, the simulator
reproduces the complete sequence of counts exactly, given the same I/O
operations and grants. The public counter needs neither the bytes nor a
guess about their presence. If the histories through this cutoff, the bit,
and the remaining driver behavior agree on mass `m` under a valid coupling,
this part of the simulation preserves all of that mass. Its contribution
to the resulting advantage bound is **1 − m**, improving on **1 − m/2**
when presence had to be guessed. The cutoff bit must already be available
at the point of use. It cannot justify an earlier read or a second
initialization of a partially consumed cursor. The cursor counts the
fixed-width V3 record. Decoded answer text can have a different length.

The original transport that supplied the receipt has a different state.
In a fresh accounted epoch, a true cutoff certifies that its reads have
already returned all 16 bytes **by the end of the cutoff row**. From the
next row on, the online publisher for this transport can always return
zero, with no hypothesis on future byte grants. The proof keeps every
read request, exact tick, failure represented in the residual observations,
private delivery, and stop decision in the comparison. A false cutoff
gives no corresponding drainage guarantee. Neither result credits the
50-byte encrypted response with another body or assumes that a receiver
has obtained a notification. [Transport accounting](read_progress_forecast.rs)
· [Native receipt and latch checker](check_canonical_io.py)

The remaining deployment obligation is a uniform bound for the two arms'
histories through cutoff and the subsequent residual observations. In
particular, the likelihood and timing of reaching cutoff and observing
each bit can still differ. The unconditional deployment bound remains 1.

## Relaxation 97. Derive addressed private reads from the requested text prefix

After a common one-shot handoff, the residual driver no longer has to
supply a matching sequence of private replies. The real game reads the
decoded result with the existing cursor. The simulator uses a private
mailbox fed by the authorized functionality. Both games generate the
addressed fragments themselves. The public counter still uses the
disclosed bit and the fixed 16-byte record width. The common driver now
supplies the public I/O operations, grants, and other public observations,
including exact times. [Joint game and native reader composition](read_private_prefix.rs)

There is an exact test for equality on each paired finite execution.
Compute the total number of private bytes requested along the **real**
history before the recipient closes or the session stops. Call that
number D. If D is zero, the private text imposes no matching condition.
Otherwise take up to D bytes of each arm's rendered answer. Retain
whether a text value exists, so a successful empty answer differs from
an absent answer on the first positive read. The full adaptive histories
agree exactly when these optional prefixes agree, conditional on the
common driver, cutoff bit, handoff grant and recipient. The proof
checks every fragment at its actual read. Before the first difference
both sides have the same history, so their next adaptive choices agree.
Computing D is part of the analysis; the simulator never needs future
requests. A denied handoff or a different destination gives this owner
no text in either arm.

The separate-driver theorem also permits different transport states, hidden
grants, coin types, and finite tape lengths. Drive each side on the real
history and compare its public rows and stopping decisions. Full histories
are equal exactly when that check passes and the requested optional text
prefixes agree. The comparison retains exact times whenever they are in
the public row. A common driver is one sufficient way to discharge this
public check. This construction compares two executions in the proof; the
ideal simulator still receives the inputs allowed by its own interface.

For two genuine Qwen records from the same weights and admitted request,
the proof also identifies exactly when different cancellation outcomes
change this history. The cutoff bit must be true, the matching owner must
receive the handoff, it must request a positive number of bytes before
close, cancellation must differ, and the uncancelled record must render
successfully (including a successful empty answer). On every other paired
path cancellation agreement can be dropped for these private fragments.
For example, an environment that closes before requesting text sees no
private difference even if cancellation would have changed the full answer.

Under a valid coupling, let m be the mass on which the earlier history,
handoff, and public rows and stopping decisions agree along the real path.
Let c be the mass *within that same
event*, in unconditional probability units, on which the requested
optional text prefixes differ. Then the full-history advantage is at most
**1 − m + c**. No independence between demand, cancellation, and timing
is required. This is a condition on the authorized functionality's decoded
answer; the simulator acquires no plaintext from the host-facing cutoff
bit. A deployment guarantee still requires a uniform bound across
admissible strategies on public behavior and any remaining prefix
differences. The unconditional advantage bound remains 1.

## Relaxation 98. Compare availability of genuine Qwen text at the addressed reader

The `availability` theorem in `read_private_prefix.rs` allows each producer
to encode the same bounded user input separately and to cancel independently.
Both records must be genuine for the same model weights. Each side can use
its own destination, handoff decision, public driver, and execution tape.
The cutoff bit and starting history are shared.

If both handoffs yield text for the addressed reader, both evaluations
necessarily ran uncancelled. Qwen canonicality for the admitted input then
gives identical text. If neither yields text, the private reads also agree.
A successful empty answer counts as available. For the complete read
histories to agree, the public rows and stopping decisions must agree along
the real history, and either demand before close is zero or the two sides
agree on text availability. Availability here is a fact used in the proof.
The host continues to receive only the existing checkpoint disclosure.

In the preceding coupling bound, m can now include paths with different
hidden handoff decisions or destinations if their earlier observable
history agrees. On that matched mass, c is precisely the probability mass
of positive demand with text available on just one side. Where availability
agrees, the private contribution is zero. Neither probability has yet
been bounded uniformly for the deployment.

For the pinned borrowed-records mailbox worker, the native checker follows
the request-validity bit from the decoder return register, across generation
and the scratch wipe, to the reply encoder argument. This is the uncancelled
selector in the source evaluator. The check concerns records returned by
that worker under the enrolled ABI. Checkpoint delivery remains a separate
obligation. The separate-deadlines service can suppress an answer on a
deadline-wait error, a failed poll, or a hangup or error flag on its peer
socket. Its producer can still complete the fixed-size record in that case.
Bounding those events on matched paths where the owner actually requests
text would address the remaining service cancellation contribution.

## Relaxation 99. Derive the service cancellation contribution from the guest poll

For the split-deadline service and the uncancelled mailbox worker,
`service_poll` in `read_private_prefix.rs` replaces the service's free
cancellation flag with the result of its deadline wait and one zero-timeout
poll. The service permits text if the wait succeeds, the signed poll result
is nonnegative, and none of POLLRDHUP, POLLHUP, POLLERR or POLLNVAL is set
in revents. The native checker follows both returning paths from the wait
through the reply encoder in the pinned service. Both paths preserve the
request-validity check.

On a path with matching public history and stopping decisions, a private
difference requires a positive cutoff bit, positive demand before close,
and a decodable uncancelled answer. Given all three, a difference occurs
exactly when these decisions disagree:

- The service handed off to the addressed reader and its guest poll permitted text.
- The mailbox worker handed off to the addressed reader.

These are facts about the two executions. The simulator needs no new
guest poll observation. For matching addressed handoffs the cancellation
part of c is therefore confined to rejected guest samples on demanded,
decodable releases. The overall bound is still 1 − m + c. A uniform
deployment bound requires evidence on the joint event and the public
history match across host strategies.

The converse in `delivered_sample` lets us infer a passing guest sample
from genuine private text after the fact. In the archived split-deadline
half-close run the client delivered all six bytes of `Hello!` even though
the relay forwarded zero receipt bytes. Under the enrolled service and
client semantics, the guest wait and poll passed in that run. The host
shutdown timestamp alone cannot determine the masked events at the guest
poll. [Half-close replay](separate-deadlines-half-close-fixture/replay.json)

## Relaxation 100. Use the local receipt result when flush can fail

The bounded private-read proof now uses the returning client's
`ReadResult::Delivered` to establish local receipt completion. The
authenticated record, its registration before the cutoff, and the
existing readiness bit determine which read buffer is available. This
works for every implementation of the verified I/O contract, including
one that accepts all 36 receipt bytes and then fails the flush. In that
case the host can observe all 36 bytes while the client withholds the
record. The application theorem then starts the post-cutoff read with a
closed buffer. The simulator uses the existing readiness bit. The local
return value stays private. [Private-read proof](read_private_prefix.rs) ·
[Authenticated record](read_authenticated_body.rs)

Successful delivery still implies that the client accepted all 36 receipt
bytes locally. On streams with the earlier completion-by-count guarantee,
the converse also holds, recovering the previous count formula. The owner
checkpoint can now use streams with a fallible flush as well. A positive
bit implies an on-time pending record and a complete local write.

The archived cursor regression exercises six response/receipt exchanges
with successful and failed flushes after all bytes are written. A
negative proof control replaces the actual delivery result with the
36-byte count and fails verification. [Cursor regression](response_io_vectors.rs)

This removes a transport assumption from the post-cutoff proof. Earlier
public observations still include the timing and outcome of any visible
I/O. Their joint distribution and the remaining private delivery
mismatches still determine the deployment bound.

## Relaxation 101. Obtain response authentication from the established client session

The reader and checkpoint proofs now take the receive key directly from
the pending client. The `exchange` theorem starts one step earlier, with
a valid established session. It runs the framed request writer and, on
success, passes its returned client state to the reader. Any delivered
record must authenticate under that session's receive key and validate
against the ID supplied to the request writer. The local stream contains
the complete request frame before the receipt. A request protocol error
writes nothing. A request I/O error can leave a prefix of the request
frame visible. Both errors bypass the response read.
[One-request exchange](read_authenticated_body.rs) ·
[Handshake key derivation](public_offer_connection.rs)

The application no longer needs a separately supplied handshake transcript,
a healthy and unused receive slot, or an assumption that the approved
response capacity is 16. Its wire buffer is still 50 bytes. A capacity
mismatch returns before reading any bytes. A failed or spent receive slot
can still consume a response, but emits no local receipt or registered
record. At a reached genuine checkpoint each of these cases yields a false
readiness bit. These cases preserve the private-read comparison even when
their earlier host-visible I/O differs. [Checkpoint](receipt_transport_cut.rs) ·
[Private reads](read_private_prefix.rs)

The established-session invariant, cryptographic primitive contract, and
the earlier proof of which peer owns the session still apply. The full
deployment bound continues to depend on the probability of matching public
observations and addressed private delivery under the allowed strategies.

## Relaxation 102. Allow a stop before the cutoff

A returning authenticated reader can register a record before the cutoff
even if the epoch stops before observing it. The genuine reader theorem
now keeps that record private on the stopped prefix. The cutoff emits no
bit, the dispatcher makes no send attempt, and the queue retains its prior
state. A dispatcher wake that occurred still appears with its timestamp.
A reached cutoff with a negative bit also releases no record, but the
negative bit remains visible. [Reader and dispatcher](receipt_transport_cut.rs)

The receipt-gated checkpoint implementation now has a verified contract
for an early observation. It returns no bit and no record, preserves its
deadline and pending record, and leaves an unused checkpoint available for
a later observation. At the first observation on or after the deadline it
consumes the checkpoint and applies the original receipt rule. Later
observations emit nothing. This covers early calls without introducing
another public poll or a retry into the deployment.
[Checkpoint operation](readiness_checkpoint.rs) · [Owner proof](read_after_cut.rs)

For two executions, the cutoff event and ensuing bounded read histories
agree exactly when their optional cutoff events agree, their subsequent
public rows and stopping decisions match along the real history, and the
requested private text prefixes agree. Each side can have its own driver,
destination, handoff decision, and execution tape. The comparison keeps
the absence of an event distinct from a negative bit even when the reader
never requests a byte. If both executions stop before the cutoff, earlier
private registration contributes zero to the private-read difference on
that prefix. A later cutoff, if execution resumes, is a new observation.
[Paired read theorem](read_private_prefix.rs)

The deployment bound still requires a uniform estimate of the joint
public-history match, including whether the cutoff was reached, and of
any remaining private mismatch on matching histories.

## Relaxation 103. Follow each dispatcher's own queue through the private reads

The paired read theorem now runs each dispatcher from its own queue,
phase, and wake/send opportunity. It retains the disclosed cutoff event,
exact wake time, and the issued send, including its bit, entry time, return
time or pending status, and outcome. The observer can also inspect the
queue. The identity projection retains the entire queue under the full
queue observation model. Each read driver starts with its own resulting
queue, so a difference first exposed by a later receive or clock observation
still enters the comparison. The starting history may depend on all the
observations at dispatch. [Dispatch and read theorem](read_private_prefix.rs)

For the same starting FIFO, the counting bound for addressed Qwen text
now also covers arbitrary modeled queue capacities. When the public
cutoff, wake, issued send, and remaining observations agree, the resulting
queues differ exactly when one FIFO appends the notification and the other
does not. Capacity only enters this test on an enqueue with an active
sender and enough room to append. Entries that are pending after enqueue
are included even when the call has yet to return. When both modeled
enqueues are feasible, the proof recovers the previous bound.
[Dispatcher comparison](public_dispatcher.rs) · [Addressed text bound](queue_publication.rs)

The model can therefore account for queue disagreement directly on each
paired path. A deployment estimate still requires the joint law of visible
dispatch events, ensuing public reads and requested private text across
allowed host strategies. The unconditional advantage bound remains 1.

## Relaxation 104. Derive the cover record from the mailbox owner's history

On the joined mailbox-owner path, the owner registers a worker record,
latches its readiness at the cutoff, waits for the client, and takes the
record once. A positive latch, a successful client join, and the take
must all have occurred before selection. At that point the selected bytes
are exactly the registered bytes. Worker exit, duplicate control events,
and a stop between join and take are covered by the owner state machine.
[Owner selection](mailbox_owner.rs) · [Mailbox implementation](trusted_mailbox_epoch.py)

The bounded private-read theorem now uses this selection directly. The
cover arm needs neither an independently supplied candidate nor a positive
external datagram read to authorize selection. Both experiments retain
their cutoff events and public histories, including whatever the receiver
observed by the comparison point. A later receive, an error, or a different
timestamp can still distinguish public histories. A selected record still
has to decode and reach the addressed reader, and only the requested text
prefix contributes to the private-read difference. The simulator receives
no extra disclosure of owner state. [Paired read theorem](read_private_prefix.rs)

In the archived atomic-release cover run, replay verified the signed offer,
local cutoff and private answer. The owner registered the record
57,903,090,508 ns before the cutoff and delivered the eight UTF-8 bytes of
`Прив` after the join and take. On this capture path the collector calls
`recv` after the owner returns. The eventual byte was `01`. This ordering
establishes that prior external receipt is unnecessary for this owner;
other profiles that explicitly wait for a receive retain their own rule.
[Owner evidence](atomic-release-accepted-cover-fixture/owner.json) ·
[Capture order](capture_mailbox_real.py)

The remaining bound depends on public-history agreement and private
delivery progress across allowed strategies. The unconditional deployment
advantage bound is still 1.

## Relaxation 105. Derive private bytes from the returned writer

For an addressed mailbox owner, let `k` be the increase in the sink's
accepted-byte count over a decoder/writer call. Given the record selected
by the owner, `write_selected` proves that the sink appends exactly the
first `k` bytes of its decoded answer. Successful return and flush failure
both imply that the sink accepted the entire answer. A write failure
leaves a strict prefix and makes no flush attempt. Refusal and successful
empty output both append zero bytes. Only the successful empty output
attempts a flush. [Executable contract](read_private_prefix.rs)

For private byte reads starting after the call returns, with the cursor
at the start of these bytes, `returned_writer_reads` carries both accepted
prefixes through the adaptive application game. Once the preceding
observations and subsequent public observations agree, the views agree
exactly when the two prefixes agree through the number of bytes requested
on the real path. This removes the independent handoff flag for this
case. The two accepted counts may differ, even across identical records.

The statement covers a single addressed byte stream without a competing
reader or unrelated payload. The deployment must still relate its selected
record and descriptor writes to the verified interfaces. Any visible
decoder status, EOF, error, or timestamp stays in the observed history.
Reads overlapping the writer still need the state at the actual probe.
The pinned helper produced refusal, empty text and `AB` on three reference
records. The CLI writer controls cover interruption, short writes, failure
and empty output, and exercise real pipes at all 1,025 lengths from zero
through 1,024. These checks give no worst-case frequency for a timing or
progress difference. The unconditional deployment advantage bound remains 1.

## Relaxation 106. Reuse evidence of atomic publication during a write

On the bounded, single-writer pipe, a positive byte count, readable poll,
or nonempty read establishes that the addressed answer was published.
The recipient can retain that fact even after it drains the pipe. A later
empty read or zero count does not require a fresh publication prediction.
This uses only replies already visible to that recipient.

For each fixed execution, index the first probe opportunity at or after
the single atomic enqueue, allowing the enqueue to stay unseen throughout
the run. The proof compares this execution with one that uses a prediction
until the reader obtains affirmative evidence. Their complete adaptive
probe transcripts differ exactly if a prediction is wrong at a reached
ordinary probe that can expose it before affirmative evidence. Such a
probe needs unread answer bytes and either a count, a poll, or a read with
positive effective capacity. A pending call, a zero-length read and an
error do not require an accurate prediction. The replay retains their
timing and status in the driver. [Proof](read_private_prefix.rs)

The paired test theorem allows each execution its own answer, enqueue
opportunity, clock and error history. Any test difference survives in the
two replayed views or one of the two predictions misses at a sensitive
probe. The result assumes one atomic publication of the modeled body and
no other payload or competing reader. The history used by the predictor
belongs to the addressed reader. Applying it to a different observer
requires that observer to have the same evidence. The bound on
unconditional deployment advantage is still 1.

A deterministic integration check places real nonblocking pipe probes
after the underlying descriptor write and before its byte count returns
to the application write loop. At sizes 1, 2, 8 and 1,024, the reader
observed readiness, consumed the bytes, and observed the empty open pipe
within that interval. [Runtime check](check_trusted_mailbox_epoch.py)

## Relaxation 107. Rule out a pipe write from an observed final miss

A recipient that has already seen the addressed epoch's negative latch
can predict an empty answer pipe for the rest of that epoch, including
before its first read. The same holds for an observed failed client join.
The owner accepts each decision once. Its transition proof establishes
that either negative observation in its log rules out a selected record,
even after further owner steps. A successful join alone and the absence
of a notification leave publication unresolved.
[Owner proof](mailbox_owner.rs)

The transcript theorem applies this rule to any existing publication
predictor. Correcting the prediction preserves every transcript the
original predictor got right. From a history containing an authentic
negative event, the corrected replay matches every subsequent adaptive
probe, regardless of the original predictor. This covers pipe publication
only. It preserves each execution's own clock, errors, close state and
other driver observations. [Application proof](read_private_prefix.rs)

The projection uses only metadata already in the recipient's history.
It may omit every owner report. A negative report used to exclude a write
must refer to an accepted decision in the same addressed epoch. At a
probe where publication could be observed, publication must come from
that owner's selected record. No assumption about the reporting delay or
the distribution of false bits enters the result. The ordinary owner
controls exercise both join outcomes, late registration, and a repeated
cutoff after the decision. The unconditional deployment bound remains 1.

## Relaxation 108. Exclude publication at probes completed before cutoff

A probe with a trustworthy completion upper bound strictly before the
public cutoff cannot observe bytes from the joined owner's selected
record. This applies even when the recipient has seen neither a readiness
bit nor a join result. The owner proof recovers the sample of the query
that actually installed the latch. Selection implies that this sample is
at or after cutoff. Repeated and rejected queries cannot replace it.
[Owner proof](mailbox_owner.rs)

The replay uses the current row's existing clock metadata when forming
the reply. The adaptive reader chooses its probe from *previous* rows.
Given the same driver for the other observations, the resulting transcripts
differ exactly when a reached, publication-sensitive probe still has an
incorrect prediction, lacks earlier affirmative evidence, and lacks a
strictly pre-cutoff upper bound. A bound equal to cutoff, an unknown bound,
or a read that crosses cutoff leaves the earlier predictor in effect.
That predictor can already use the negative owner reports from relaxation
107. [Application proof](read_private_prefix.rs)

The clock condition is operational. For any reported upper bound used
at a sensitive observation of published data, the selected record's latch
sample must be no later than that bound. On a shared monotonic clock,
a sample after the probe returns bounds its observation. Across clocks,
include the possible offset and sampling error, or supply no bound.
The replay needs this metadata available in its driver when constructing
the row. This result supplies no distribution for the clock metadata itself.

In a local check using the ordinary receipt slot and a real Linux pipe,
a nonblocking read returned would-block about 200 ms before cutoff. A
second read was observed asleep in the kernel before cutoff and returned
one byte 342,491 ns after cutoff. Its entry timestamp would have classified
it incorrectly. The check exercised this ordering with a test byte.
The unconditional deployment bound remains 1.

## Relaxation 109. Stop predicting publication and closure after hangup

For the private pipe carrying one atomic answer, the recipient can stop
predicting both publication and final writer closure once it observes a
hangup or EOF. A poll showing readability together with hangup establishes
that the writer has closed *and bytes remain*. Replay serves the buffered
suffix using the reader's actual cursor and transfer limit. An empty
hangup or EOF establishes that the pipe is drained. Subsequent probes
also retain their ordinary, pending, and error behavior.

The theorem compares complete adaptive transcripts. When the remaining
driver observations agree, the transcripts differ exactly if a probe
reply differs through the first end observation, inclusive. Later
guesses about publication and closure can be arbitrary. The rule uses
the recipient's existing read demand and poll flags. A positive-capacity
read returning zero bytes certifies EOF, while a zero-capacity read,
would-block, or zero byte count gives no such certificate.
[Transcript and raw reply proofs](read_private_prefix.rs)

This uses an addressed pipe with no competing payload or reader, one
final close of all write descriptors, and no reopening for writing.
Publication and close can first become visible at the same probe.
Error, short-read, and timing laws remain in the driver. The Linux checks
exercised duplicate and final descriptor closes at 1,024 nonempty answer
lengths and both close orders at all 1,025 lengths including zero.
The unconditional deployment advantage bound remains 1.

## Relaxation 110. Compare only the answer bytes the pipe reader consumes

The two atomic pipe executions may now carry different answers, including
different lengths, with separate driver states. Starting at cursor zero,
their full adaptive transcripts agree exactly when both conditions hold.

- On the path chosen by the reader from the actual left-hand observations,
  the two executions agree on each row's metadata, reply kind, returned
  byte count, count result and poll flags, as applicable to that call.
  These comparisons use the two answer lengths and the respective driver
  steps. The reader still chooses its next action from the actual bytes.
- The answers agree through the final cursor on that path. A short read
  advances the cursor only by the number of bytes actually returned.
  Pending calls, errors, counts and polls consume no answer bytes.

Thus a difference confined to an unread suffix of equal length contributes
zero content error. Different lengths can still be distinguished by a byte
count or a later read. For a finite set of equally weighted paired runs,
the difference in any test's acceptance rates is bounded by the fraction
that fails either condition. Interpreting this fraction as a deployment
bound requires the two marginals to represent the original executions.
No such fraction has been established across all allowed host strategies.
[Transcript and test bound](read_private_prefix.rs)

In a real-pipe check using the pinned record decoder, answers `AB` and
`AC` gave the same initial count, readable poll, first byte, and remaining
count. The second byte distinguished them. For `A` and `AB`, the initial
poll flags and first byte agreed, while the initial counts differed.
The unconditional deployment advantage bound remains 1.

## Relaxation 111. Count matching pipe observations in each execution law

For a fixed adaptive reader, choose any distinct complete views and one
reference execution producing each view. A view includes the reader's
initial known context, exact metadata at every probe, and all its replies
up to the stop. Evaluate each reference against each arm separately. A
candidate contributes its weight if the initial context, width-based rows,
and consumed answer prefix match. The reference drives these checks with
its actual history. The reader can branch on a private byte.

For every named view this count gives its exact mass in that arm, even
when several different answers, drivers, or tapes produce it. The arms
can use different integer weights, numbers of tickets, and total masses.
For positive totals, the advantage of any final test is at most

```text
1 − sum over distinct named views v of min(Pr_left[v], Pr_right[v]).
```

Unlisted views require no certificate. Each view's two probabilities come
from their respective original laws. This removes the requirement to
choose paired runs and prevents repeated credit for the same transcript.
[Marginal count and application bound](read_private_prefix.rs)

For an illustrative pair of finite laws, assign weights 3 and 1 to
`AB` and `AC` on the left, and 3 and 3 on the right. Hold all other
observable rows fixed. With one single-byte read, both laws put all their
mass on `A`, giving advantage 0. With two reads, the test for `AB`
has gap 1/4, exactly the bound from the two named views. The byte results
were checked with the pinned decoder and real pipes. The weights and
common metadata are illustrative. A deployment bound requires a lower
bound on shared observable mass across all allowed strategies; the
unconditional bound remains 1.

## Relaxation 112. Compute the exact pipe advantage from a complete finite real law

For a fixed adaptive reader and probe horizon, a complete weighted real
view table suffices. It can contain repeated transcripts and zero-weight
rows. The proof derives its distinct positive-weight views and evaluates
each directly against the separate ideal law. A reference execution for
each named view is no longer required. Replay uses the proposed history
to choose the next probe, checks its visible result and consumed bytes,
and verifies the stopping point. It therefore rejects a truncated view
even if every supplied row agrees.

With positive total masses the exact maximum over final tests is one minus
the sum of the smaller normalized mass from the two arms at each real
view. An attaining test accepts exactly the listed views whose normalized
real mass exceeds their ideal mass. Ideal-only views require no listing.
The test observes only the reader's context and complete transcript.
This calculation retains visible timing, return status and private bytes.
[Replay and exact advantage theorem](read_private_prefix.rs)

The archived read-chunk captures illustrate why completeness matters.
Both runs returned the same three byte chunks spelling `Прив`, then EOF,
with the same requested lengths. Their first read brackets lasted 61,300
and 35,519 ns respectively. For empirical laws assigning unit mass to
each arm's single capture, the byte-and-demand projection gives distance
0. Including the bracket duration gives distance 1, attained by a test
for a duration over 50,000 ns. The threshold was chosen after inspecting
these two recordings. They supply no deployment frequency or
strategy-uniform bound. The unconditional deployment bound remains 1.
[Real capture](dispatcher-real-read-chunks-fixture/summary.json) ·
[Cover capture](dispatcher-cover-read-chunks-fixture/addressed-reference.json)

## Relaxation 113. Evaluate adaptive readers from the real action logs

For a fixed finite probe budget, the exact advantage and an attaining
test can be computed from the actions on positive-weight real views.
For each such view, replay its recorded probes in order against the ideal
law, checking every visible row, consumed byte and stopping point. Any
reader policy agreeing with those actions on those prefixes gives the
same ideal probability to that view. Its behavior on ideal-only histories
can change their replies and the acceptance probability of other tests.
The overlap with the real law and the maximum test advantage stay fixed.

The logs admit a concrete policy when each has one action per row, fits
the budget, and agrees with every other log at shared prefixes in the
same initial context. This includes the choice to stop when a log ends
before the budget. At the budget limit there is no next decision.
The proof constructs a reader from those logs, using stop for uncovered
histories. The exact bound holds for every compatible completion.
[Action-log replay, exact law and policy construction](read_private_prefix.rs)

In a real-pipe example the real answer always began with `A`. Both
policies read one byte and stopped after `A`. The illustrative ideal law
returned `A` with probability 3/4 and `B` with probability 1/4. After
`B`, one policy stopped and the other polled and read another byte. The
ideal histories differed, yet the exact advantage was 1/4 in both cases.
The example fixes the other observed metadata and uses chosen weights.
It does not bound the maximum over different actions on real prefixes.
The unconditional deployment bound remains 1.

## Relaxation 114. Reduce the read sizes in the worst-case reader search

At cursor zero, the bounded private pipe has 1,027 representative probes, comprising
byte count, poll, and read capacities 0 through 1,024. After the reader
consumes bytes, the largest representative is the remaining capacity
under the 1,024-byte bound. At cursor 1,024 the menu retains both read(0)
and read(1). On an empty open pipe the former returns immediately with
zero bytes and the latter can return would-block. Stopping and deciding
are available separately from the probe menu.

For the application's driver that supplies a step from the visible row
history, replacing an oversized request by its representative preserves
the complete adaptive transcript, including the model's clock and error
fields. Each arm can have its own driver. With finite execution laws
expressed in equal total weight units and a fixed probe budget, the
existing optimal-reader recursion computes the maximum over the finite
menu and exhibits a policy attaining it.

The theorem also covers tapes whose behavior depends on requested sizes
and prior actions. It compares the original and capped paths in each arm
through their first unequal observable row. For each reader the finite
menu optimum plus the two arms' probabilities of such a difference
bounds its advantage. In this form, an oversized request that changes a
later timestamp or error can contribute even when the immediate bytes
agree. A bound for every reader requires these probabilities to be
bounded uniformly. [Reduction and strategy bound](bounded_pipe_menu.rs)

For the illustrative `AB`/`AC` laws in relaxation 111, enumerating
all 1,027 initial probes on real pipes gave a one-probe maximum advantage
of 1/4 with fixed timing metadata. Read(2) attains it. Count, poll,
read(0) and read(1) each gave zero. The enumeration used the stipulated
probabilities for the two answers.

Real nonblocking pipes returned the same data, would-block and EOF results
for 65,536-byte reads and their representatives at all 1,025 answer
lengths. This check establishes byte outcomes for those runs and supplies
no equality law for timing. The unconditional deployment bound remains 1.

## Relaxation 115. Bound every pipe reader from partially known laws of unequal weight

The finite-menu reader search can use certified parts of the two original
laws. Give it the total weight of each arm and the weights of the tapes
that have been justified. The totals can differ. The proof multiplies
each certified tape weight by the opposite arm's total, preserving every
tape's actions and replies. Unspecified executions can produce arbitrary
test results. No coupling or timing model for those executions is needed.

Let C be the least normalized classification error mass that any reader
with the finite probe menu and given budget must incur on the certified
parts. It is the sum of real rejection mass and ideal acceptance mass, minimized
over reader policies. Each mass uses its full arm's denominator. For an
arbitrary read size the advantage is at most 1 − C plus the probability
in each arm of a visible difference from capping the reads *on certified
tapes*. Using the trivial upper bound of 1 as well is always valid. For
the row-history pipe drivers in relaxation 114 these two corrections are
zero. For action-dependent drivers a strategy-uniform result needs a
uniform bound on the corrections. With complete finite laws the proof
exhibits a finite-menu policy attaining 1 − C.
[Weighted partial-law theorem](bounded_pipe_menu.rs)

For example, give the real law total weight 4 and the ideal law total
weight 6. Certify real weights 2 for `AB` and 1 for `AC`, and ideal
weights 3 and 1 for the same answers. With common metadata and one probe,
the certified shared mass is at least 2/3 for every reader, so arbitrary
uncertified answers leave advantage at most 1/3. Assigning the remaining
weights to `AD` on the real side and `AE` on the ideal side attains
1/3 with read(2). Enumeration on real pipes checked all 1,027 probes for
these specified weights and byte observations. Those weights do not
establish certified mass in the deployment. Its unconditional bound
remains 1.

## Relaxation 116. Cancel common decision changes from oversized reads

For a fixed reader and final test, measure the acceptance changes when
the original requests replace the capped requests. In each arm, add the
certified probability of rejection becoming acceptance and subtract the
probability of acceptance becoming rejection. Use the full arm
denominator. The real change minus the ideal change is the exact
correction to the certified acceptance gap. The partial-law interval of
relaxation 115 can be translated by this signed correction. Its endpoints
lie within the previous interval, which charged every changed transcript.
The reader and test still see all timing, errors and returned bytes.

There is also a strategy-uniform consequence. When the certified laws
share a portion of equal normalized weight with identical interactive
behavior on every action history, that portion contributes zero to the
signed correction for every reader and test. Its oversized calls can
change timing, replies and decisions arbitrarily. The verified structural
certificate exhibits the same weighted tapes in both arms after
cross-multiplying their weights. Only the residual certified portions
need the oversized-read error bound. The finite-menu calculation still
includes the shared tapes. [Decision and shared-law proofs](bounded_pipe_menu.rs)

For illustration, put weight 3/4 on a common `AB` tape and 1/4 on `AC`
in the real law or `AD` in the ideal law. Give the common tape a visible
flag for requests exceeding 1,024 bytes and keep the residual tapes'
metadata fixed. Accept if the flag is set or the bytes equal `AC`.
Going from read(1024) to read(65536) raises acceptance by 3/4 in each
arm. The signed correction is zero and the gap stays at 1/4. A read of
two bytes attains 1/4, and identical behavior on the common 3/4 bounds
every reader by 1/4. Real pipes supplied the bytes in this check. The
weights and size flag were stipulated. No such shared probability mass
has been established for the deployed timing laws. The unconditional
deployment bound remains 1.

## Relaxation 117. Certify overlap along reachable raw probe paths

A probability certificate can now use the two arms' separate reply laws
at each probe history, even when their internal schedules differ on other
probe choices. Assign a lower bound on shared mass to each credited path.
Use unconditional mass in units of the product of the two arm totals.
The following checks suffice.

- At a credited path, each arm must reach that path with at least the
  claimed mass. This covers a reader that stops there.
- For every possible next probe, its distinct observable replies must
  lead to child paths whose credits sum to at least the parent's credit.
  The child path includes the actual request and the full reply. At the
  horizon, only the stopping check is needed.
- A path assigned zero credit needs no further checks. Uncertified runs
  may produce arbitrary test results within their share of each arm.

Let C be the root credit divided by the product of the arm totals. Every
adaptive reader within the probe budget and every final test have advantage at
most 1 − C. The induction follows the probe actually chosen by the
reader. It preserves the joint law of successive timestamps, errors and
private replies. This certificate covers arbitrary read sizes directly,
so it requires no error term for capping requests. Establishing the
child inequality includes oversized reads wherever credit is claimed.
[Reached-path bound and example](bounded_pipe_menu.rs)

A two-probe example illustrates the role of history. Give both arms a
fair visible marker on the first probe. The real schedule keeps its bit
on every call. The ideal schedule flips its underlying bit on polls.
Every single-probe reader has advantage 0. Count followed by poll reveals
whether the two markers agree, giving advantage 1. The example uses
stipulated tape laws. The deployment still needs evidence of positive
root credit under its own observation laws, and its unconditional
advantage bound remains 1.

## Relaxation 118. Derive the largest path credit from the two laws

Given finite weighted run laws for the two arms, the proof derives the
largest credit allowed by the checks in relaxation 117. This removes
the need to supply a credit for each history. At the last observation,
take the smaller of the two masses reaching that history, using the
same cross-normalization as before. At an earlier history, the credit
must also fit the sum of child credits for each possible next probe.
Take the largest integer satisfying all those inequalities. Zero always
qualifies, and the stopping masses give a finite upper bound.

The root result divided by the product of the arm totals gives C in the
advantage bound 1 − C. Any other credit satisfying the same checks is
at most this large. The definition quantifies over every read size,
so evaluating it on a specific system can require a proof about whole
classes of requests. A numerical deployment bound still requires evidence
that the supplied run weights lower-bound the real and simulated
observation laws. Unknown mass keeps its full allowance.
[Derived bound and maximality proof](bounded_pipe_menu.rs)

## Relaxation 119. Establish when finite read-size searches become exact

For each fixed pair of finite weighted laws and finite probe budget,
there exists a finite read-size limit at which the largest certifiable
overlap equals the unrestricted value. Every larger limit gives the same
value. This holds even when an oversized request changes an exact timestamp
or a later reply. Count and poll remain available at every limit.

The proof takes a history where the overlap is below the smaller stopping
mass. Since the weights are integers, some actual probe prevents one more
unit of overlap. For this probe only finitely many reply rows occur under
the two laws. The proof includes the request size and a sufficient limit
for every one of those continuations. Recursing to the probe horizon
gives a single sufficient limit at the root.

The limit depends on the laws. For any proposed limit, two deterministic
one-probe laws can agree at every tested size and differ by one visible
clock tick at the next size, giving advantage 1 there. Thus observing a
plateau during a finite search cannot certify that the limit has been
reached. Establishing a specific deployment value still requires evidence
about larger requests and the original timing laws.
[Finite-limit theorem and one-tick example](bounded_pipe_menu.rs)

The archived read-chunk collector requests 1, 3, and then 1,024 bytes on
each subsequent call. Its own read-size limit is therefore 1,024. Its
observations cannot establish that 1,024 suffices for a different
reader. On the x86-64 test host, Python also rejected read sizes of
2^63 and 2^64 with an overflow exception on an open pipe. A wrapper
error has its own visible outcome. The unrestricted model keeps the
size and its effects in scope.
[Collector demand schedule](dispatcher_reads.py)

## Relaxation 120. Measure one reader's overlap from unpaired batches

For a fixed bounded adaptive reader, collect complete real and simulated
histories in preassigned batches. The two arms may use different batch
sizes. For each distinct complete history, take the smaller of its two
observed frequencies and sum those minima to obtain the batch credit.
Use all planned slots as the denominators, including failures to capture.
An unlaunched or inconclusive slot earns zero credit. Its latent outcome
can be arbitrary within its share of the batch. A confirmed empty stopped history
is a valid observation. Equality includes exact ticks, private replies,
public records and signals. All observer-visible context must be encoded.

For any final test, each unit of batch credit occurs either at a history
the test rejects in the real arm or at one it accepts in the simulated arm.
Thus the credit plus the real acceptance fraction is at most one plus the
simulated acceptance fraction, even with missing histories. The same
argument applies to the complementary test. Conditional on earlier
batches, assume that each arm's expected acceptance fraction for the full
planned slots equals its original probability for every measurable test.
This assumption permits dependence among captures within a batch,
including dependence across arms. The expected batch credit is then at
most one minus the reader's distinguishing advantage. No list of
probable executions or probability estimates for individual histories
are needed.

Let t be a candidate upper bound on that expected credit. Multiply the
initial error probability by (1 + credit)/(1 + t) at each batch. Under
the candidate bound the conditional expected capital cannot increase.
The probability of ever reaching one is at most the initial error
probability. Verus checks the batch inequalities and crossing bound for
finite conditional outcome trees. For general measurable histories the
same conclusion follows by taking conditional expectations of the
nonnegative capital stopped at its first crossing. The scorer inverts
the final product with exact rational arithmetic and rounds the
advantage upper endpoint outward.
[Batch proofs](read_risk.rs) · [Scorer](prefix_distance.py)

Run `python3 prefix_distance.py --batch-audit PLAN SAMPLES` in this
directory, or use the same plan with the capture campaign. For example,
the following plan fixes 32 batches with two attempts per arm in each.

```json
{"batch_alpha":"1/20","left":{"planned":64,"batch_size":2},"right":{"planned":64,"batch_size":2}}
```

The samples object contains ordered `left` and `right` arrays. Use
`null` for each missing slot. The campaign preserves the reserved slot
number even if earlier evidence is missing. Fix the reader, plan, batch
membership and capture configuration before observing results. Supply
complete histories from the original experiments. Captures with an
unobserved in-scope field must be treated as missing.

With two exact histories in reverse order across the arms in each of
32 illustrative batches, the scorer returns a 95% upper confidence
bound of 0.178737 rounded up. Assigning those same 64 observations
per arm to one batch returns 1. The example demonstrates the
dependence assumption and is synthetic. Deployment evidence for a
single reader would bound that reader. A uniform bound still requires
coverage of every permitted reader, and the unconditional deployment
advantage bound remains 1.

Scoring the archived real and cover read-chunk traces as one batch with
one capture per arm gives zero shared mass even for just the read view
(requested lengths, start and end ticks, and returned bytes). Those
recordings therefore supply no positive batch credit for the full view.
[Real reads](dispatcher-real-read-chunks-fixture/summary.json) ·
[Cover reads](dispatcher-cover-read-chunks-fixture/addressed-reference.json)

## Relaxation 121. Allow the capture laws to vary across batches

The batch audit can now transfer evidence to deployment at the end of a
fixed campaign even if individual batches have different real or simulated
acceptance rates. Fix the same reader and final test throughout. Orient
the test so the deployed real acceptance probability is at least the
simulated probability. In each batch take the conditional expected
difference of the two full-slot acceptance fractions, given the preceding
batches. The average of those signed differences over the planned batches
must reach the deployed difference within a declared allowance. This must
hold with probability one over the campaign, for each final test in scope.
The individual arm rates may move together arbitrarily. Signed deviations
in different batches can cancel.

For example, a campaign can balance known strata in the proportions of a
specified deployment mixture. The original acceptance rates can vary
between strata. With known normalized weights and stable within-stratum
laws, sum the positive deployed-minus-capture weight shifts for the
real arm and the positive capture-minus-deployed shifts for the
simulated arm. Their sum bounds the allowance needed for any oriented
test, including its complement. For instance, moving 1/100 of just the
real arm's total weight between two strata costs at most 1/100. The balance argument must include the stratum in the
transcript whenever the observer can see it. A guarantee for a mixture
does not establish the same guarantee for a host allowed to select the
worst stratum.

To see how the transfer works, write u for each batch's conditional mean
credit. Relaxation 120 bounds u plus the oriented conditional acceptance
gap by one. Using each batch's own factor (1 + credit)/(1 + u) gives
conditional mean one for the product update. For B planned batches,
the arithmetic–geometric mean inequality bounds the product of the B
denominators by (2 − deployed gap + allowance) raised to B. The final
confidence endpoint therefore increases by at most the allowance, with a
cap of one. Taking tests approaching the reader's supremum gives the same
bound for its advantage. Verus checks the varying conditional ceilings,
the product inequality, and the transfer from signed gaps for finite
conditional outcome trees. The conditional-expectation argument extends
to measurable histories as in relaxation 120.
[Proof](read_risk.rs) · [Batch scorer](prefix_distance.py)

The plan accepts an optional exact fraction string `average_gap_slack`,
which defaults to zero. Fix the allowance before inspecting the results
and justify it independently. The transfer applies at the planned batch
count. An interim report with every unfinished slot counted as missing
is conservative for that fixed endpoint. Using the number of finished
batches as a new endpoint would require a transfer bound at that prefix.

In a synthetic 32-batch campaign the real arm always returns A. The
simulated arm returns A in the first 16 batches and B in the last 16.
For the equal deployment mixture the true advantage is 1/2. The batch
scorer gives a 95% upper bound of 0.712173 at zero allowance and
0.762173 at an allowance of 1/20, rounded up. The fixtures still supply
no strategy-uniform transfer bound for the deployed system.


Conditioning on previous batches matters. In a second example, one fair
coin chooses the simulated answer for all 32 batches. The marginal
advantage for one deployment draw is again 1/2. On the branch where
every answer matches, the reported upper bound is below 1/2. This
happens with probability 1/2. Averaging over the two coin outcomes
would therefore give a false 95% confidence claim. The pathwise
condition excludes that use of a single shared draw.

## Relaxation 122. Reuse captures across adaptive readers

An audited pipe reader can supply evidence for a different target reader.
Replay the target on the audited reader's complete rows until the target
stops, uses its probe budget, or requests a different next probe. A stop
returns the exact target prefix, including all its timing, errors and
private replies. A differing request leaves the outcome unresolved.
Within each arm this requires the response to the same action history
to be the same on the same execution tape. Reader-specific code, clocks
or resource effects that change the response before the first different
action require separate evidence. The two arms can have different laws.

Let D bound the audited reader's advantage for every test. If replay is
unresolved with probabilities x and y in the two arms, the target's
advantage is at most min(1, D + min(x,y)). To see this, classify each
audited log once treating an unresolved decision as rejection and once
as acceptance. Both classifiers are tests of the audited reader's view.
The target's acceptance rate in either arm lies between their rates,
whose difference is precisely that arm's unresolved probability. Using
both intervals gives the smaller correction. A target that only stops
earlier inherits D. The finite weighted tape theorem allows unequal arm
totals. [Reader replay and transfer](bounded_pipe_menu.rs)

For a direct confidence bound on a family of readers, the batch plan
accepts `probe_sequences`. Each sequence lists exact recorded signal
values. Its prefixes describe the allowed next probes. After each reply
a reader may stop or choose any enabled continuation based on its entire
view. The scorer groups captures by their full action and reply prefixes.
At a stop it takes the smaller normalized prefix mass. For each enabled
probe it sums the credits of that probe's distinct next replies. It takes
the smallest of the stopping and probe values. A missing probe contributes
zero. All frequencies retain their full planned denominators.

For each permitted reader and test, the root credit fits the sum of real
rejections and simulated acceptances in the batch. At a stop the smaller
mass fits the arm whose decision contributes. On continuing, captures
with the chosen signal split into disjoint next replies. Captures with
a different signal contribute no child credit. The same root credit
therefore works for the entire family in the batch confidence proof,
without a separate error probability for each reader.
[Tree inequality](read_risk.rs) · [Batch scorer](prefix_distance.py)

Predeclare the probe menu. The signal must identify the complete action,
and each credited prefix must contain everything the target observes
through that point. The example assumes a common initial context and a
stop that ends observation. Any visible setup, side effects after a stop,
or additional observer channels must be included in a deployment
argument. The average-gap condition in relaxation 121 applies to the
target readers' original laws. Bounding it only for the logging reader
does not suffice for the direct family audit.

For `"probe_sequences":[["count"],["poll"]]`, a synthetic 32-batch audit
with one matching count and one matching poll per arm per batch gives
credit 1/2 and a 95% advantage upper bound of 0.634053 for the whole
menu, rounded up. Replaying only the first one-byte read of the archived
read-chunk pair gives zero credit because its exact clock rows differ.
The deployment-wide unconditional bound remains 1.

## Relaxation 123. Use the planned slots for each first probe

A bounded reader starting from a fixed public context either stops or
chooses one first probe. A campaign can reserve slots for each possible
first probe, then apply relaxation 122 to the adaptive continuations
within those slots. Normalize each arm by the number of slots assigned
to that first probe. Take the minimum credit over the allowed first
probes in each batch. A reader stopping before its first probe sees the
common initial context. If the reader observes a varying context before
it chooses, that context and choice also need coverage.

The denominators come from the plan. A missing capture or a different
first action earns zero continuation credit and still consumes its
assigned slot. If either arm has zero slots for a permitted
action, the batch credit is zero. No scheduling condition for the
later adaptive probes is relaxed.

For a design-based justification, consider one arm and one target
reader. Fix the potential final test decision at each of N slots,
conditional on the preceding batches. If s slots are assigned to this
reader's first action, each slot must have inclusion probability s/N
conditional on those decisions. The expected acceptance fraction in
the assigned slots then equals the acceptance fraction across all N:
each accepting slot contributes (s/N)/s. Dependence among the slots and
across arms is permitted. A uniform shuffle of fixed action counts is
one way to obtain the inclusion probabilities when assignments do not
affect the potential outcomes. This applies the campaign-average transfer
condition to the full set of slots, removing a separate representativeness
assumption for each first-probe group. Verus checks the identity for a
finite assignment law. [Assignment proof](read_risk.rs)

In a batch plan, `first_probes` in each arm lists one signal per planned
slot in reservation order. Signals must be root actions in
`probe_sequences`. To shuffle independently within each batch and arm
before reservation, run `audit_campaign.py init DIRECTORY PLAN
--shuffle-first-probes` with Python. The campaign stores the resulting
assignments. A capture reader can retrieve its registered signal using
`audit_campaign.py probe DIRECTORY FOLDER`. The lookup reports the
assignment. The capture reader must perform the probe and record its
actual signal and complete observations. The scorer always groups by
the stored assignments. Assignment labels, setup time, and interference
that affect deployed observations still need to be modeled. A public
schedule alone cannot establish conditional independence.
[Campaign](audit_campaign.py) · [Scorer](prefix_distance.py)

With the same 32 synthetic batches as relaxation 122, each arm has one
assigned count and one assigned poll per batch. With the stipulated
representative slots and matching exact replies, the minimum batch
credit rises from 1/2 to 1. The 95% upper bound for the two-action menu
improves from 0.634053 to 0.178737, rounded up. The archived pair with
one assigned one-byte read per arm still gives zero credit. Its exact
clock rows differ. The unconditional deployment bound remains 1.

## Relaxation 124. Allow biased first-probe assignments

The batch audit can now use a one-sided inclusion probability bound for
each slot and probe. Given earlier batches and the slots' latent target
outcomes, suppose the chance of assigning a particular slot to probe q
is at most u. In a batch of N slots in that arm, a confirmed matching
observation contributes weight 1/(N u) when u is positive. For any fixed
test the expected contribution of an accepting slot is at most 1/N.
Applying this fact to real rejections and simulated acceptances bounds
the expected overlap credit by one minus the oriented gap across the
full slots. Relaxation 121 then transfers the campaign average to
deployment under its stated allowance.
There is no need for equal inclusion probabilities, independence among
slots, a positive inclusion floor, or a fixed realized group size.
[Weighted assignment and batch ceiling proofs](read_risk.rs)

Keep all exact rows, missing slots, and enabled continuations in the
reader tree. Cap the final batch credit at one. A rare assignment can
represent more than one slot's ordinary share, so individual realized
weighted histograms can have total mass above one. The proof uses their
conditional expectations. It does not treat those histograms as
normalized execution laws. For positive u the weight is sharp for an
individual slot using only that upper bound: if its true inclusion
probability equals u and it accepts, any larger weight would give it
expected mass greater than 1/N.

In either assigned arm of a plan, set `first_probe_caps` to a list such
as `[{"probe":"count","upper":"3/4"},{"probe":"poll","upper":"3/4"}]`.
A single fraction applies to every slot. A list of fractions follows
reservation order and has one entry per planned slot. In this mode an
unlisted probe uses u = 1. An empty list therefore works even for fully
outcome-dependent assignments, provided matched probes still reproduce
the target observations on the same execution. Absence of the field
selects relaxation 123's equal-inclusion normalization. The plan and
bounds must be fixed independently of the observed captures. Checking
a shuffled schedule for consistency cannot establish its conditional
inclusion probabilities if assignments change measured behavior.
[Scorer](prefix_distance.py) · [Campaign](audit_campaign.py)

For the 32-batch count-or-poll illustration, upper inclusion bounds of
1/2, 3/4 and 1 respectively yield batch credits of 1, 2/3 and 1/2.
The corresponding 95% advantage upper bounds are 0.178737, 0.482281
and 0.634053, rounded up. In a separate two-slot biased example with
true count advantage 1/2, treating assignments as balanced gave
expected credit 3/4. Using the slot-specific caps reduced expected
credit to exactly 1/2. Both examples use stipulated laws. The archived
one-byte reads still produce zero credit under u = 1 and the
unconditional deployment bound remains 1.

## Relaxation 125. Account for later probe choices through the reader's stopping point

A logger can sample a multi-probe script once, or select its next action
after seeing a reply. The audit can now use an upper bound on the chance
that the logged actions follow the target reader through each prefix.
Exact response times, earlier stops and missing observations stay in scope.

For example, a logger that always sends `count` and then chooses uniformly
between `poll` and `read` independently of the slot's potential target
transcript can declare the following in each applicable arm of the plan.

```json
"probe_step_caps": [
  {"prefix":["count","poll"],"joint_upper":"1/2"},
  {"prefix":["count","read"],"joint_upper":"1/2"}
]
```

At each action prefix, `upper` bounds the conditional probability of
following the next action given the prefix was reached. `joint_upper`
bounds the probability of following the entire prefix. Either field may
be omitted and defaults to one. Both declarations must hold given past
batches and the slot's latent target transcript, uniformly over the
covered slots and reply histories. With an assigned first-probe group,
these are bounds within that group. The group assignment receives its
own weight only once. Caps must be justified before looking at the logs.

Starting from one, the scorer sets the new prefix bound to the smaller of
the previous bound times `upper` and the declared `joint_upper`. It
divides the original slot weight by that result at the current node.
A reader stopping earlier uses only the weight earned through its own
stop. For a uniform draw from a fixed list of scripts, the fraction
starting with the target prefix is a joint cap when the draw is independent
of the target transcript and the logger follows its assigned script.
Reusing a draw across steps generally precludes multiplying marginal
action frequencies. The existing requirement that matching actions
reproduce the target observations on the same execution still applies.

For a fixed reader and slot transcript, `prefix_reach_bound` proves
the recurrence bounds the probability of reaching its stop.
`stopped_prefix_assignment` then bounds the expected weighted contribution
of each classification event by its full-slot mass.
`stopped_prefix_credit` bounds tree credit by summing classification costs
at that reader's stopping nodes. Applying these bounds to genuine
rejections and cover acceptances supplies the existing batch advantage
inequality for each allowed reader. [Verus proof](read_risk.rs) ·
[Scorer and plan fields](prefix_distance.py)

In a 32-batch illustration with four slots per arm per batch, both arms
observe the same two count replies at the same exact ticks and exercise
both continuations for each reply. The half-probability joint caps above
raise overlap credit from 1/2 to 1 in each batch. At 95% confidence and
zero transfer slack, the advantage upper bound falls from 0.634053 to
0.178737 (rounded up). On the archived genuine and cover captures, the
one-byte read already differs in exact timing. Scoring that read followed
by a three-byte read with unit caps gives zero overlap credit and an
advantage upper bound of 1. [Regression examples](test_batch_audit.py)

## Relaxation 126. Use the successful select before an addressed pipe read

Both chunked-output collectors wait for read readiness on the addressed
stdout pipe, sample the monotonic clock, then call `read`. A ready
descriptor can have data, final closure, or both. In the bounded
single-publication pipe model, once that wait succeeds, the ordinary
read result at a fixed effective capacity is already determined by the
pipe state at the readiness sample. Data persists until consumed by the
sole reader. Final closure of an empty pipe prevents a subsequent write.
Thus the proof can reuse the state at readiness for the following read
even when the writer closes between the two calls. This removes a second
prediction of pipe availability during that interval. The clock, effective
transfer limit, interruptions, errors and the time taken to report the
result remain in the application view. [Pipe proof](read_private_prefix.rs)

For a completed capture, a nonempty first read also establishes that
publication occurred by the preceding successful readiness sample.
The post-select clock reading is an upper bound on that sample. An EOF
alone supplies no such upper bound. Replay now checks the positive
read against this earlier clock and reports its publication upper bound.
New captures also bracket the wait with a clock reading before select.
These deductions require an ordinary read-ready result on the modeled
anonymous pipe, a single atomic publication before final close, and no
other reader or payload. The later positive result supplies retrospective
evidence only for executions that actually reach it.
[Collector and replay check](dispatcher_reads.py)

| Archived first read, nanoseconds after its arm's public target | Genuine | Cover |
| --- | ---: | ---: |
| Post-select clock, latest possible publication | 3,468,005 | 14,162,850 |
| Post-read clock | 3,529,305 | 14,198,369 |
| Time between those samples | 61,300 | 35,519 |

The two publication intervals can overlap. Their upper endpoints alone
give no lower bound on a difference in enqueue times. The collector
still reported different exact first-read times in the two captures,
and the deployment advantage upper bound remains 1.
[Fixture and live pipe checks](test_dispatcher_reads.py)

## Relaxation 127. Allow partial writes between readiness and the read

The dispatcher's first demand is one byte. For that read, the conclusion
of relaxation 126 holds even when the writer appends the answer in pieces.
Take the stream prefix written by the readiness sample and the longer
prefix written by the read. The reader's cursor stays fixed between
these cuts. After final closure the prefix cannot grow. A successful
readiness wait means that at least one unread byte exists or the pipe is
closed. These conditions allow the writer to stall, fail after a prefix,
or append arbitrarily many further bytes while the reader is descheduled.

For an ordinary completion at the same effective capacity, the read gives
exactly the reply it would have given at readiness if and only if the
stream did not grow or enough bytes were already present to fill that
capacity. This always holds for capacity zero or one. For a larger
capacity the distinction matters. A live pipe control makes one byte
available, waits for readiness, then appends a second byte. A one-byte
read still gives the first byte, while a two-byte read gives both.
[Verus theorem](read_private_prefix.rs) · [Live control](test_dispatcher_reads.py)

In an adaptive comparison, keep the original metadata, return status
and effective capacity at each read. Until the first differing reply,
the reader makes the same choices and has the same cursor. Replacing
each successful selected read by the reply at its own readiness cut can
therefore first change a transcript only at a reached read whose capacity
exceeds the bytes then available and whose stream subsequently grows
before the read. For any test, the probability of reaching such a read
bounds the change in acceptance under this replacement. Stops before
that read incur zero cost. This argument uses the same execution up to
the differing reply and requires no independence of reader and writer.
The timing and failure behavior of the two original arms still need a
comparison.

Replay now gives an upper time bound for each byte in every completed
capture, even without an atomic write. For each nonempty read the first
byte was present by the post-select clock, and every other returned byte
was present by the post-read clock. A positive-capacity read returning
EOF certifies that the final writer had already closed by the preceding
successful select, since an unread byte would have persisted. This uses
the sole reader and final-close semantics. In the archived eight-byte
Qwen runs the resulting last-byte bounds are 3,747,124 ns and
14,359,143 ns after target for genuine and cover respectively. The
final-close bounds are 3,859,222 ns and 14,397,667 ns. All four are
upper endpoints for individual runs. The unconditional deployment
advantage upper bound remains 1. [Replay comparison](compare_cover_transport.py)

## Relaxation 128. Use a buffered hangup to fix the remaining written bytes

The chunked collector now waits with Linux `poll` and retains the readiness
mask. The previous `select` result combined readable data and final
closure. On the addressed anonymous pipe, a hangup can occur while bytes
remain buffered. The collector can then establish that no more bytes
will arrive before *any* subsequent read, even if multiple writes
produced the answer. This evidence applies from the first returned
hangup onward and requires no advance estimate of the writer's exit time.

The proof allows each successive writer step to append bytes, close, or
leave the stream unchanged. After final close, each such step preserves
the written bytes and the closed state. Induction from the observed
hangup gives the same complete written prefix at every later read.
The single reader still advances its cursor normally, and each ordinary
reply uses the actual effective transfer capacity. In the adaptive
comparison of relaxation 127, a read preceded by this hangup consequently
cannot be the first mismatch due to intervening growth. The reader learns
the mask when the wait returns. The identity of unread bytes is available
to replay from the completed capture and is not disclosed by the mask.
[Proof](read_private_prefix.rs) · [Collector](dispatcher_reads.py)

Replay uses the post-wait clock at the first hangup as an upper bound
on both final close and the arrival of every byte eventually drained.
A wait reporting an open pipe places a lower bound on close at its
pre-wait clock. Replay rejects a subsequent open indication after
hangup, missing masks in a masked capture, and a data flag inconsistent
with the positive-capacity read. Paired replay records the masks for
each arm that captured them. Older captures retain their previous per-byte bounds. Any
application comparison using the new collector must include the masks
and clock readings visible to its observer. A stopped run before hangup
receives no early-close credit. [Comparison](compare_cover_transport.py)

Four local runs decoded the archived Cyrillic Qwen response record
with the pinned reference executable. All returned the same eight bytes.
One reported buffered hangup on the first read, one on the second, and
two first reported hangup on the final EOF wait. A separate live pipe
test waits for a six-byte writer to exit before collecting. Its first
wait certifies all six bytes while the reader still consumes three
successive chunks. The local runs do not establish a deployment
frequency for early hangup or matching masks and times across the two
arms. The unconditional deployment advantage upper bound remains 1.
[Live pipe test](test_dispatcher_reads.py)

## Relaxation 129. Predict all successful readiness masks from one bounded draw

For the chunked reader, one integer threshold suffices when the final
written length is known. At a successful wait, let the cursor be the
number of bytes already consumed. Before the threshold, return `POLLIN`.
From the threshold onward, return `POLLHUP` and include `POLLIN`
exactly while the cursor is below the written length. This rule needs
only the cursor at that wait and works even if the reader stops after
seeing the mask and before doing its next read.

To see that a threshold exists, take the cursor at the first observed
hangup. Every earlier successful wait on the open pipe had data. The
collector consumed at least one byte between successive waits, so those
earlier cursors were strictly smaller. After hangup the written prefix
is fixed by relaxation 128. If the run stops without seeing hangup, use
the written length at its last cut as the threshold. Every observed
cursor was then strictly smaller. This reasoning permits partial writes
and arbitrarily correlated writer and reader timing. Repeat polls at
the same cursor without an intervening positive read require a different
predictor. [Threshold and bounded-draw proofs](read_private_prefix.rs)

If the written length is L, a uniform private draw from the L+1 possible
thresholds gives probability at least 1/(L+1) of reproducing the entire
mask sequence. If only a bound B is available, draw a pair consisting of
a length from 0 through B and a threshold from 0 through that length,
uniformly over all pairs. There are (B+1)(B+2)/2 tickets. Verus checks
that a matching ticket exists for each stopped execution and that the
prediction uses only the drawn ticket and the current cursor. The blind
match probability is at least 1/45 for an eight-byte limit, or 1/525825
at the 1024-byte interface limit. With eight known written bytes it is
at least 1/9. A bound on produced text is a length limit when the writer
can fail after a prefix.

For the application comparison, fix the original execution tape and
reader coins independently of the extra private draw. Replay its other
observations and actions through the common history. A matching ticket
then preserves the reader's next action at every reached wait, by
induction on that history. The probability above bounds agreement on
the masks under this replacement. The occurrence and exact time of the
wait, read payloads, errors, intervening observations and all remaining
differences between arms still enter the application bound. No new
hangup or length disclosure is needed for the blind draw.

For a completed masked capture, the compatible thresholds form an
inclusive interval from one plus the last open cursor (zero if none)
through the first closed cursor. Replay regenerates every mask and checks
it against the capture. In four local runs on the eight-byte Cyrillic
record, two gave [5,8] and two gave [0,0], so the known-length draw would
match those particular mask sequences with probabilities 4/9 and 1/9.
These observations give no deployment frequency for the intervals. The
unconditional deployment advantage upper bound remains 1.
[Replay](dispatcher_reads.py) · [Threshold tests](test_dispatcher_reads.py)

## Relaxation 130. Derive the readiness ticket budget from the linked Qwen decoder

The bounded V3 response parser accepts at most two token IDs. With the
linked tokenizer tables, each token contributes at most 128 bytes to the
decoded answer, accounting for UTF-8 repair across token boundaries. The
checker runs a verified predicate on every token slice in the compiled
inference export. The pure proof reserves three bytes for an incomplete
scalar and charges each input byte for the possible output and change
in reserve. In particular, byte 80 immediately following E2 (both hex)
extends a pending three-byte scalar, with zero additional charge. This
allows the check to cover the long em-dash token while keeping the
per-token budget at 128. Skipped special tokens, decoder errors and a
final replacement character are included. [Tokenizer certificate](answer_length.rs)

The application proof follows the parsed record through text selection
and bounds every prefix accepted by the addressed writer. Success,
empty output, refusal, short writes and flush failure all satisfy the
same 256-byte limit. The two-token record containing ID 56940 twice
decodes to exactly 256 ASCII spaces. The compiled checker exercises that
record, so 256 is sharp over accepted wire records. Reachability of this
particular pair from an admitted prompt is not required for the upper
bound. [Application proof](read_private_prefix.rs) · [Build and table check](check_addressed_delivery.py)

In relaxation 129's blind prediction, the public bound of 256 gives
257 × 258 / 2 = 33,153 possible length and threshold pairs. At least one
reproduces every successful wait mask through the reader's stop. This
raises the guaranteed mask match probability from 1/525,825 to
**1/33,153**, including when the simulator has no record, length or
writer-success signal. The guarantee retains the single-reader condition
and a positive read between successive successful waits.

If the simulator already knows a nonempty rendered answer has length A,
and that writer can publish only zero or all A bytes, one extra ticket
covers a suppressed write. The A+1 other tickets cover every hangup
threshold after a full write, giving a mask match floor of **1/(A+2)**.
An empty rendered answer has just one possible successful wait mask.
The unbuffered mailbox CLI offers the whole answer to the descriptor.
Its ordinary atomic-pipe case has executable controls. The reference
decoder has a different stdout path. Running the pinned `open` helper
on a pipe under `strace -e trace=write,writev` showed one 256-byte write
for IDs 56940,56940 and **two** one-byte writes for IDs 198,87 (newline
and x). The public 1/33,153 result permits a stop between these writes.
[Mailbox writer controls](check_trusted_mailbox_epoch.py) · [Reference writer](../../examples/v3_private_record.rs)

This improves the unconditional length budget for the mask component.
Matching poll return times and the remaining host-visible history still
requires a joint comparison. The unconditional deployment advantage
upper bound remains 1.

## Relaxation 131. Certify readiness before entering the timed wait

For the addressed anonymous pipe, a successful unread-byte count Q at
reader cursor P establishes that exactly P+Q bytes have entered the
pipe. A subsequent poll at cursor C below P+Q is already readable at
entry. With the cursor fixed during that poll, it remains readable at
every later writer step, including final close. A previously observed
final hangup also establishes continued readiness at an empty cursor.
Verus proves that the number of initial steps of the wait with a false
readiness predicate is zero in these cases. This uses a sole reader and
an append-only writer, and permits partial writes and arbitrary scheduling.
At C = P+Q an open pipe can be empty. [Proof](read_private_prefix.rs)

For a coupled application comparison, at waits certified on both arms
the writer contributes zero delay waiting for the readiness predicate
to become true. The wait's start time, scheduling before and during the
system call, completion or interruption, exact report time and mask still
enter the observed history. The collector deadline supplies a timeout
argument. It gives no bound on when the thread is scheduled to record a
return. A zero count without a preceding hangup leaves readiness at poll
entry unresolved: the writer can act after the count and before the poll.

The optional `--count-before-wait` flag on `session.py launch` or
`observe` enables chunked output capture and brackets an FIONREAD call
before each poll. Replay reports which waits were certified ready at
entry. It also bounds each byte's publication by the post-count clock
of the first sample containing it, and from below by the pre-count clock
of the last sample excluding it, when available. Existing read and
hangup evidence can further tighten the upper endpoint. Paired comparison
retains each arm's counts and clock readings. Applying counted captures
to the original observer requires accounting for the extra system call,
its visibility and any effect on scheduling. Missing observations receive
no count-based credit. [Collector](dispatcher_reads.py) · [Comparison](compare_cover_transport.py)

Four local runs of the pinned decoder used the archived eight-byte Cyrillic
response. In one the initial count was eight, certifying readiness at the
first poll. The other three counted zero and bracketed first-byte arrival
within 389,958 ns, 206,538 ns and 203,591 ns respectively. All four counted
seven and four queued bytes before their second and third polls. Those
waits needed no further writer progress. These are measurements of the
local decoder. The archived genuine and cover comparison lacks the count
samples, and the unconditional deployment advantage upper bound remains 1.
[Regression tests](test_dispatcher_reads.py)

## Relaxation 132. Compare when corresponding bytes could first exist

For each byte of a common addressed answer, replay aligns the two runs
at their respective public targets. If one arm had published the byte by
offset u and the other could first publish it at offset v, with u < v,
then their cumulative published byte counts differ throughout [u,v).
Replay unions these intervals over the answer bytes separately for each
direction. The calculation also works when the reader has already
consumed some of the bytes. The result describes cumulative writes:
a claim about the unread queue additionally needs each arm's read cursor.
[Writer-cut proof](read_private_prefix.rs) · [Paired comparison](compare_cover_transport.py)

The cover collector samples its clock after receiving the addressed record
and checks the record before passing it to the decoder. This supplies a
lower publication bound for every answer byte even when the first count
already found data. An observed count excluding the byte can raise that
lower bound. The genuine collector's positive-read upper bounds work
with or without count samples. Empty or overlapping intervals receive
no certified lead. This uses the actual record-to-decoder ordering for
the captured profile. An implementation that prepares output before that
handoff would need its own lower bound. [Delivery order](addressed_reference.py)

In the earlier Cyrillic runs without count samples, the genuine arm had
published its first byte by 3,468,005 ns after target. The cover decoder
could first receive its record at 6,316,791 ns after target. Together
these certify a 2,848,786 ns interval of different publication progress.
The two upper endpoints reported by relaxation 126 alone could not certify
that interval. No assumption about how long either write syscall took
enters this comparison. [Genuine evidence](dispatcher-real-read-chunks-fixture/summary.json) ·
[Cover evidence](dispatcher-cover-read-chunks-fixture/addressed-reference.json)

## Relaxation 133. Derive the cover probability of a pre-cutoff wait sample

For the chunked collector, consider the event that the first pre-poll
clock sample occurs strictly before the arm's own public cutoff. In
counted mode this same sample also bounds the count return from above. A stop
before that sample gives a negative result. In the joined cover path a
positive notification precedes sending the addressed record; the
consumer receives and checks that record before starting output collection.
A missing notification or failed join cannot start this collector. Together
with a monotonic local clock, this ordering makes the event impossible
on the cover path, including on stopped executions. Prestarting the
decoder process leaves this ordering intact. [Reference implementation](addressed_reference.py)

For a fixed input and strategy that can observe the pre-poll sample and
public cutoff, the acceptance gap of this test is exactly the genuine
probability of a pre-cutoff sample. The application advantage for that
observer is at least this probability. No estimate for the cover arm,
common clock origin, pairing of runs, or assumption about scheduling
after readiness enters this lower bound. The formal finite-law theorem
allows different supports and weights in the two arms. For general laws
the same identity follows because the cover event is empty almost surely.
The ordering also applies when the collector takes its pre-poll sample
without the optional count. Each profile has its own genuine probability.
If the timestamp is private instrumentation, transferring this lower bound
to another observer requires that observer to see an equivalent event. [Proof](read_private_prefix.rs)

A fresh pair of non-debug Nitro launches used the enrolled genuine and
cover clients with a 210-second cutoff and the same addressed Cyrillic
input. Both returned `Прив` (eight bytes). Strict replay with
`--require-count-before-wait` checked the signed offers, both read
histories and the reference output. The table uses each arm's own cutoff.

| Observation | Genuine | Cover |
| --- | ---: | ---: |
| First pre-poll sample relative to cutoff | −27,088,319,845 ns | +107,721,674 ns |
| Unread counts before successive waits | 0, 7, 4, 0 | 8, 7, 4, 0 |
| Waits certified ready at entry, numbered from one | 2, 3 | 1, 2, 3, 4 |
| First positive read return relative to cutoff | +102,772,109 ns | +107,792,550 ns |

At the public dispatch target (cutoff plus 100 ms), the genuine first-byte
publication upper bound was +2,723,668 ns and the cover record handoff
was +2,737,991 ns. This certifies a 14,323 ns genuine publication lead
even though the genuine first post-read sample came *after* that cover
handoff. The first pre-poll test gave different results on this pair.
One pair establishes occurrence; it leaves the genuine event probability
unmeasured across the deployment. The unconditional deployment advantage
upper bound remains 1. [Genuine replay](dispatcher-real-counted-wait-fixture/replay.json) ·
[Cover replay](dispatcher-cover-counted-wait-fixture/replay.json) ·
[Paired timing comparison](dispatcher-cover-counted-wait-fixture/comparison.json)

## Relaxation 134. Start both chunked readers after public forwarding

The previous cover collector first sampled the pipe after receiving the
addressed record. New chunked cover sessions allocate an anonymous pipe
before handling the request. Its read end belongs to the relay collector.
Its write end becomes the pinned private decoder's stdout at process
creation. Keeping a write descriptor open through startup lets the reader
wait even when the decoder has yet to start. Completing public forwarding
authorizes the first read opportunity on each arm. The cover relay records
the public receipt and enters the collector without acquiring the protected
producer lock or joining the decoder. Both collectors use the same loop,
including the optional byte count. [Capture path](session.py) ·
[Pipe reader](dispatcher_reads.py)

The protected consumer still waits for the positive notification, joined
client success and matching local record before feeding the decoder. The
first poll may consequently start before the record arrives. A positive
byte or positive count still requires record delivery. On a final miss
the decoder receives no record, its stdin closes and the reader can
observe EOF. A confirmed empty answer and a refusal retain their distinct
decoder outcomes. The capture is accepted only after checking the result
and stream. [Owner and replay checks](addressed_reference.py) ·
[Live success and miss test](test_forwarded_reader.py)

For every finite stopped schedule, Verus proves that removing private
actions preserves the first reached sample after public forwarding.
If the two schedules of forwarding and actual sampling agree, the
timestamps and the pre-cutoff test agree, regardless of the order or
presence of private delivery. In particular, the previous zero cover
probability for a pre-cutoff sample no longer follows from delivery
ordering. Verus also proves that a fresh empty pipe retains a writer
through every successful setup prefix when the child inherits the writer
before the parent closes it. Until delivery, exit or abort, the modeled
queue count is zero and a poll reports neither data nor hangup.
The probability of matching the actual schedules remains open. Receipt timing, interruptions, elapsed time before
sampling, earlier observer-visible pipe allocation and descriptor
handoff, public and private worker resource effects, masks and data
availability still enter the joint application comparison. The full
deployment advantage upper bound remains 1. [Stopped-schedule theorem](read_private_prefix.rs)

Use the normal `--private-read-chunks` or `--count-before-wait` session
option. The old serialized captures retain their original replay rule.
Paired replay with `--require-forwarded-reader` requires the new cover
profile and checks both first samples against the corresponding public
receipt sends. [Paired replay](compare_cover_transport.py)

Strict replay paired the new non-debug Nitro cover capture with the
archived genuine capture at the same 210-second cutoff. The first
pre-poll clock samples occurred 0.132 ms and 2.974 ms after the respective
receipt sends, or 27.088 s and 26.862 s before cutoff (genuine, cover).
Both initial counts were zero. Both streams subsequently returned the
same eight UTF-8 bytes for `Прив`. On reads two and three the genuine
poll reported data alone, while the cover poll reported data and hangup.
The reader-start change therefore removes the earlier ordering obstacle
in this pair while leaving a directly observed writer-lifetime difference.
One pair gives no worst-case frequency for either timing or hangup.
[Replayed comparison](dispatcher-cover-forwarded-reader-fixture/comparison.json)

## Relaxation 135. Retain a writer until a public close opportunity

On both chunked dispatcher paths, the relay duplicates the payload pipe's
write descriptor before starting the public client. A timer thread holds
the duplicate without writing. On a completed session it closes the
duplicate at its first scheduled opportunity at or after one second past
the existing public cutoff. The one-second offset is an implementation
choice. A stopped or failed session may leave the ordinary path early;
context cleanup cancels the timer and releases its descriptor. Successful
replay records the actual close call bracket. A delayed close or producer
that still holds a writer delays the final hangup. [Descriptor owner](writer_retirement.py)

At a probe, hangup means that both the guard and the last other writer
have released. For an execution with both releases, its effective close
time is the later of the two actual releases. A writer that remains open
through the observation prevents hangup throughout that prefix.
For matching byte availability, the producer's exit order is immaterial
at every probe before guard release in both executions. With partially
written streams and independent sample times, a poll differs exactly if
the arms differ on unread-byte presence or on whether the effective close
has occurred. Queue counts still report the unread sizes. This permits
delayed timers, unfinished producers and host-selected stops in the pipe
comparison. The joint proof still needs the laws of timestamped host
observations, including timer activity, byte publication and failures.
The unconditional deployment advantage bound remains 1.
[Guard and segmented probe proofs](read_private_prefix.rs)

For the hangup bit alone, each arm may supply its own weighted law of
close brackets and observer stops. At a stop, the mass whose upper
endpoint has passed is a lower bound on the probability of hangup.
The mass whose lower endpoint has passed is an upper bound. Subtracting
opposite endpoints from the two probability intervals bounds the signed
difference for the hangup test. An unknown upper endpoint can extend
indefinitely. The result permits dependence between the stop and the
bracket within each arm and requires no pairing across arms. Applying
it to deployment requires evidence for those marginal laws under the
host strategy in question. [Marginal hangup theorem](read_private_prefix.rs)

A fresh pair of 210-second non-debug Nitro sessions passed strict replay.
Both delivered the eight UTF-8 bytes for `Прив`, with queued counts
`[0,7,4,0]`, data alone on all three payload polls, and hangup on the
final poll. Relative to the public writer-retirement target, the final
close brackets were [649663,1119890] ns genuine and [556610,1130403] ns
cover. They overlap, so these measurements force no interval of hangup
disagreement. Any such difference at a common stop in this pair lies in
[556610,1130403) ns. Byte publication still differs: from 2.014 ms to
4.466 ms after the dispatch target, at least one byte was certified
present on the genuine path and absent on cover. Both the close brackets
and this byte interval describe the two executions.
[Paired captures and replay](dispatcher-cover-writer-retirement-fixture/comparison.json)

## Relaxation 136. Stage one complete payload behind a public time gate

Both chunked capture paths now route the bounded producer stdout through
a staging pipe. At 500 ms after the existing readiness cutoff, a separate
publisher can start collecting that output. It accepts arbitrary positive
read fragments through EOF, checks the 1024-byte decoder limit, and
publishes the complete nonempty stream in one blocking write within the
recipient pipe's atomic-write limit. An empty stream produces no write.
The publisher can wait for a late producer after the gate. This preserves
late valid payloads and can delay the answer. The one-second writer
retirement rule still applies to the recipient pipe. The half-second
offset is an implementation choice; the replay retains the actual gate
and syscall timestamps. [Publisher](staged_dispatch.py)

For every stop before the publication target with a recipient writer
still open, the model gives zero queued bytes, a poll with neither data
nor hangup, and EAGAIN for a positive-length nonblocking read.
The result permits any producer progress or private completion time.
Once the gate is open, the exact recipient comparison at a common cursor
depends on the actual atomic publication cuts, remaining bytes and final
hangup in each arm. For finite bounded streams, the buffer proof covers
all decompositions into positive reads, including the empty sequence.
A terminal read authorizes the concatenation; overflow or an earlier
abort cannot authorize a partial stream. A short recipient write fails the
capture and can expose its transferred prefix on that failure path. [Proof](read_private_prefix.rs)

A host with access to the staging pipe can still observe the producer's
original byte timing. A Linux regression test observes the staging pipe
as readable while the recipient pipe is empty. The full host view also
includes scheduler effects, interruptions, failures and cleanup. The
unconditional application advantage bound remains 1.
[Linux regression tests](test_staged_dispatch.py)

For one stopped recipient snapshot, a finite execution law is summarized
by the probabilities of publication, final writer closure, and closure
without publication. These determine all four joint state masses. Let
`a`, `b` and `c` be the respective genuine-minus-cover differences and
define `pos(x) = max(0,x)`. The exact distinguishing advantage of
the two flags together is
`pos(-a-c) + pos(a-b+c) + pos(b-c) + pos(c)`. A poll at cursor zero with a
known nonempty payload exposes both flags. When closure without publication
has equal mass on both arms, the result simplifies to
`max(|a|, |b|, |a-b|)`. Each arm can use its own stopped law. No
independence assumption between publication and closure is required.
The signed differences remain deployment obligations, and a sequence of
timestamped polls can disclose more than a single snapshot.
[Snapshot law and maximizing test](read_private_prefix.rs)

For a sequence of recipient observations, the joint timing matters.
A verified two-stop example has identical flag distributions at every
fixed time. Publication is early or late with equal probability, and
closure is also early or late with equal probability. The two paths
differ in which publication time accompanies which closure time. A test
that remembers the first poll distinguishes these histories with
advantage 1. This is an example in the model.

For an adaptive reader, the history proof compares the arms only through
the reached prefix. Their actual sample clocks and internal kernel outcomes may differ.
At a shared cursor, different short-read limits can expose the same
remaining suffix. Kernel EAGAIN and an ordinary empty-open nonblocking
read can produce the same reply. A count ignores hangup, and a pending
call samples neither flag. The proof establishes equality of the
transcripts exactly when no reached probe exposes a difference in its
metadata or reply. Under a finite coupling of the original laws, the
probability of that first observable difference bounds every test of the
stopped recipient transcript. The bound retains timestamps the observer
can see.
[Stopped transcripts and coupling bound](read_private_prefix.rs)

The atomic pipe model treats publication as one cut shared by count,
read and poll. Replay also retains the two write syscall brackets alone.
Each byte of a successfully transferred answer was published after write
entry and by write return. This gives a conservative per-byte envelope
even if different bytes became visible at different instants. It requires
neither an exact kernel timestamp nor matching probe linearization.
[Per-byte envelope](read_private_prefix.rs)

Strict replay of fresh non-debug Nitro captures recovered the same
eight UTF-8 bytes for `Прив`. Both recipients saw counts [0,7,4,0] and
poll masks [1,1,1,16]. Relative to the public publication target, the
genuine write ran from 809052 to 848947 ns and the cover write from
1862145 to 2450478 ns. Every answer byte had been published on genuine
and none on cover throughout [848947,1862145) ns. The 1.013198 ms
interval follows from the disjoint write brackets alone. The cover
decoder had already completed 393.739 ms before the target. Elapsed
time from the publisher's gate sample to write entry was 0.402 ms
genuine and 1.465 ms cover. This pair locates a remaining discrepancy
after the gate; its frequency under the original laws remains open.
[Paired replay](dispatcher-cover-staged-publication-fixture/comparison.json)
· [Cover decoder and clock](dispatcher-cover-staged-publication-fixture/addressed-reference.json)

## Relaxation 137. Complete the buffer before checking the public release clock

The default chunked publisher now drains source stdout to EOF before
checking the unchanged half-second release target. It keeps the bounded
buffer on the publisher thread. Once complete, that thread needs no
further poll, source read, queue transfer or worker join before issuing
the recipient write. Early buffers wait for the public target. Late
buffers still take the normal delivery path. Replay records the buffer
completion, the clock sample permitting release, and the write bracket.
It checks completion against the source authorization and gate sample.
The earlier profile retains its original replay semantics.
[Publisher](staged_dispatch.py) · [Regression tests](test_staged_dispatch.py)

The stopped-schedule proof folds every valid fragmentation of at most
1024 bytes into the same immutable answer on EOF. After this point,
removing source actions and pre-target clock samples preserves the
publisher state and the timestamp of its first write decision. The
projection retains cancellation. For an empty answer the decision skips
the syscall. This removes pre-target read fragmentation and its timing
from the release decision once the buffer is complete. The sender still
has to run. Delays before entering a timed wait, wake latency, actual
write entry and return, and interference from private work remain in the
deployment comparison. Earlier source reads and their wakeups can be
visible to the host. [Buffered release proof](buffered_publication.rs)

For the recipient pipe with a fixed answer and a finite joint law of
publication and final closure times, a common continuation for each time
pair suffices. The two arms may assign different probabilities to the
pairs. Every adaptive recipient test then has advantage at most the total
variation distance of those joint laws. This upper bound requires no
specified polling grid. It still requires that the other visible clocks,
kernel outcomes and metadata be reproduced by the continuation. The
evidence-only buffer timestamp supplies no new simulator input.

For a non-consuming poll sweep on a known nonempty answer, each sampled
time exposes both flags. Replacing each event time by the first sampled
tick at or after it preserves the entire sweep. An event beyond the last
sample and an event that never occurs have the same representation. Two
sweeps agree exactly when these two rounded times agree. On distinct
rounded pairs the test selecting bins with greater genuine probability
attains the joint total variation distance. This identifies the exact
two-dimensional distribution needed for that sweep. It leaves off-grid
polls and all other host channels in the original application comparison.
[Finite cut laws and sampling theorem](buffered_publication.rs)

Different conditional kernel laws can also be used. For a shared timing
bin with original masses `p_i` and `q_i`, the preceding adaptive
transcript theorem supplies a conditional error `e_i` from a coupling
of that bin's continuations. The finite mixture bound is
`1 − Σ min(p_i,q_i)(1 − e_i)`. A one-sided bin needs no continuation
comparison. This accounts separately for unmatched timing mass and for
other observable differences on matched timing mass.
[Conditional transcript error](read_private_prefix.rs) · [Verified mixture inequality](read_risk.rs)

Strict paired replay recovered the same eight UTF-8 bytes for `Прив` in
two fresh non-debug Nitro runs. The genuine buffer completed 395.746 ms
before the release target and the cover buffer 396.503 ms before it.
Gate sample to write entry took 729 ns genuine and 929 ns cover. In
the previous pair those intervals were 0.402 ms and 1.465 ms.
Relative to the unchanged publication target, replay brackets atomic
publication in [349695,875526] ns genuine and [347316,781798] ns cover.
The intervals overlap. These captures certify no period when only one
arm had published. The possible interval is [347316,875526) ns; the
write brackets alone give [347316,928114) ns. For an unconsumed poll,
hangup adds a second possible interval [500434915,502546235) ns relative
to the publication target. These are timing envelopes for this pair.
The original deployment advantage upper bound remains 1.
[Paired replay](dispatcher-cover-prebuffered-fixture/comparison.json)

## Relaxation 138. Bound an adaptive poll strategy by its query budget

For a known finite joint timing law and a nonempty unread answer, the
successive actual poll times can be chosen from earlier flag replies.
Only the order of polls and the two event times matters to this
flag-only calculation. A tick between support times returns the flags
of the previous support time. Polls before the first event are constant.
A repeated sample in the same interval returns the same flags. Thus a
chronological strategy using at most k polls can skip or sample each
distinct support time. Other timing observations are still part of the
full deployment view.

At a stop the best signed payoff is the positive part of the remaining
genuine-minus-cover mass. At each tick the recursion compares skipping
it with spending one poll and taking the sum of the best continuations
on its four possible replies. Verus bounds every such strategy, including
early stops, and constructs one attaining the bound. No probability law
for the host's choice of stop is needed. An exact-rational calculator
accepts JSON rows with integer `publication_ns` and `closure_ns`
(`null` allows an unobserved event) and `genuine` and `cover` masses
given as integers or rational strings. Run `poll_advantage.py LAW --polls K`
with Python. [Optimality proof](adaptive_poll_budget.rs) · [Calculator](poll_advantage.py)

A weaker certificate needs only a uniform bound d on the absolute
probability difference of every rectangle of publication and closure
times. Each reached response path intersects one interval for each
event. With two persistent flags, k chronological polls have at most
(k+1)² feasible terminal paths. The verified upper bound for a normalized
pair is min(1, (k+1)² d / 2). For instance d=0.01 and two polls would
give 0.045 for the flags. Neither that discrepancy nor a two-poll limit
has been established for the deployment.

An illustrative pair of four equiprobable joint outcomes per arm has
genuine times (2,3), (1,4), (4,4), (1,5) and cover times (1,3), (2,5),
(0,5), (4,5). The optimal advantages for zero through three polls are
0, 1/2, 3/4 and 1. Two fixed poll times achieve at most 1/2 on this
law. The test enumerates all chronological two-poll choices, including
the reply-dependent second choice. [Regression tests](test_poll_advantage.py)
