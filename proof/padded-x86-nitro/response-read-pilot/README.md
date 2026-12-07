# First response body read on the selected Qwen release

Run the existing native client launcher four times in succession with the rebuilt
x86 EIF, original public `hello` input and two-token limit on the available Nitro
parent. Retain every launch in order, including setup failures. Stop on a failed
cleanup or an unexpected active enclave. Do not replace failed trials.

For a completed exchange, inspect the first upstream response body receive
after the four-byte response header. Record the requested and returned length
and the elapsed monotonic time between the return of the final upstream request
send and the return of the response header read. Mark any launch without a
replayable exchange as unresolved. The one-read prediction succeeds when the
first receive returns the entire 61,470-byte response body.

This pilot checks a candidate simplification of the real transport. The full
simulator can model partial reads. The same-host consecutive launches have no
established independent sampling law, and this experiment supplies no ideal-arm
frequency or upper bound across environments.

## Observations

All four fresh, non-debug launches completed the encrypted exchange and restored
the original enclave inventory and small huge-page allocation. The verifier
checks the issued offer against its launch and challenge at the recorded times.
The socket replay checks the order, demand, returned bytes and parent clock
brackets of every call against the public frame transcript.

| Trial | Response body bytes returned by successive reads | Request send return to complete response header return |
| --- | --- | ---: |
| 1 | 61,470 | 1,794,310,030 ns |
| 2 | 57,344 + 4,126 | 1,790,076,448 ns |
| 3 | 61,470 | 1,788,703,998 ns |
| 4 | 61,470 | 1,851,209,684 ns |

An always-complete first body read disagrees with one of these four journals.
On uniform replay of exactly these four trials the split-read test accepts with
probability 1/4. If each prospective trial had split probability at most
1/65,536, the union bound puts the chance of at least one split in the four at
most 4/65,536, even with dependence. The experiment does not identify these
marginals with the deployment laws. A simulator that also splits reads can
agree on this test. Full-journal credit requires correspondence on its other
observations, including timing and private deliveries.

## Effect on the seven loss ceilings

| Loss in the x86 corollary | What this experiment establishes | Missing input for the 1/65,536 ceiling |
| --- | --- | --- |
| Packet disagreement | Exact real response frames and receipt checks for four completed trials | Synchronized real and ideal stopped ballots and their original packet weights |
| Real and ideal exterior losses (two ceilings) | Real read sizes and clock brackets on the reached calls | The retained probability on each arm over the original histories and allowed actions |
| Real and ideal uncovered attachments (two ceilings) | Four identified real executions under the fixed public workload | An original attachment population on each arm, including unobserved and stopped outcomes |
| Real and ideal deployment transfers (two ceilings) | Verified launch identities, real partial reads and elapsed times | Corresponding model transitions and a qualified coupling for each arm, including agreement away from its designated exceptional cut |

[Seven-term theorem and premises](../../padded-v2-x86-coverage-corollary/README.md) ·
[Public trial archives](public-trials.tar.gz) · [Replay receipt](evidence.json)

Replay using the original native client and rebuilt verifier in the pinned Linux
proof environment. The output directory for extraction must be empty.

```sh
source scripts/env.sh
pilot=proof/padded-x86-nitro/response-read-pilot
trials=$(mktemp -d)
tar -xzf "$pilot/public-trials.tar.gz" -C "$trials"
python3 -B "$pilot/check.py" "$CLIENT" "$REBUILT_VERIFIER" "$trials" > "$trials/replay.json"
cmp "$trials/replay.json" "$pilot/evidence.json"
```

## Non-vacuous bounds for response-read observations

Consider a public replay simulator that uniformly selects one of the seven
completed pre-pilot exchanges listed in `compare.py` and emits its ordered
response body read lengths. Compare it to a uniform draw from the four
completed pilot exchanges. A terminal test sees only the indicated projection.
For any such Boolean test the largest possible acceptance probability gap is
the total variation distance between the projected laws.

| Input available to the terminal test | Exact maximum gap on these finite laws |
| --- | ---: |
| Whether the body required more than one read | 1/28 |
| The complete ordered list of body read lengths | 2/7 |

Two of seven historical bodies split and one of four pilot bodies split,
giving the binary gap `|2/7 − 1/4|`. For the full pattern the only shared
list is the single read of 61,470 bytes. Its common probability is
`min(5/7, 3/4) = 5/7`. A test accepting either of the historical split
patterns attains the resulting gap of 2/7. These are exact finite replay
results under explicit uniform weights. Timing, private deliveries and
unobserved future runs are outside this comparison. In the proof environment
run `python3 -B proof/padded-x86-nitro/response-read-pilot/compare.py`.

A separate minimax statement applies to the split bit alone. In an experiment
that reports only this bit, a simulator with a private fair coin produces a split
bit with probability 1/2. For any real split probability p, every Boolean test
on the bit has gap at most |p − 1/2| ≤ 1/2. The extremes p=0 and p=1 show that
no fixed Bernoulli parameter can give a smaller uniform worst-case ceiling.
This bound assumes both experiments present a bit to the test, for example by
restricting the experiment to completed responses. It requires no independence
assumption on the pilot launches and establishes no bound on response availability.

### A passive deadline and the read pattern together

Keep the same seven-row simulator and four-row pilot laws. Give the terminal
test a bit indicating whether the complete response header arrived within a
chosen deadline after the last request send returned. Over all nonnegative
deadlines and all tests of this bit, the exact maximum gap is **3/4**. At
1,794,310,030 ns three pilot trials and zero historical trials meet the
deadline. Sweeping zero and each observed delay covers every possible vote
change, including equality at a deadline.

If the test also receives the ordered body read lengths, the exact maximum is
**1**. For example, accept when the header arrived by 1,851,209,684 ns and
the read pattern was either [61470] or [57344, 4126]. All four pilot trials
and zero historical trials satisfy this predicate. The two historical trials
that met the deadline had different split patterns. Consequently this replay
simulator also has gap one for any larger observation interface that includes
these measurements and admits this test on the same two finite laws.

The deadline is scored on a completed trace. Interrupting the run at the
deadline would change what the observer can see. The maximizing deadline was
selected using both archives; the calculation makes no statistical claim for
future launches.

### A public simulator for the joint observation

A second simulator uses the most frequent historical body-read pattern
(lexicographically first on ties) and a fair private coin. The coin selects
one of two header delays. Calibration rounds the shortest historical delay
down and the longest up to powers of two in nanoseconds. On the seven
historical runs this gives a single 61,470-byte read and delays of
1,073,741,824 or 2,147,483,648 ns. This construction was devised after the
pilot was examined; only the seven historical rows enter calibration.

For any positive finite weighted population of completed exchanges, let
`m` be the fraction whose body pattern equals this simulator's pattern and
whose header delay lies in the inclusive calibration interval. For **every
single passive deadline** and **every Boolean test of the deadline bit and
the entire ordered body-read pattern**, the gap is at most
**1 − min(m, 1/2)**. Allow arbitrary dependence between the real read
pattern and delay. For a given test, if the two simulator outcomes have
different votes, its acceptance probability is 1/2. If the votes agree,
every covered real observation must have that vote, since its deadline bit
agrees with at least one endpoint. This proves the bound in both directions.
[Strict weighted proof](bracket.rs)

Three of the four pilot rows are covered, giving `m = 3/4` and a ceiling of
**1/2**, down from **1** for replaying the historical timings directly.
Exact enumeration attains 1/2 at the fast endpoint: no pilot header has
arrived, and half of the simulated headers have arrived. The elapsed times
themselves remain distinguishable: all four pilot delays lie strictly
between the two simulated times. Two passive deadline bits can therefore
separate these same populations exactly. Timing a live simulator and
scoring stops or private deliveries require separate evidence.

The [checker](bracket.py) compiles the theorem with the pinned verifier,
rejects a mutation claiming excess credit, calibrates the public schedule,
and enumerates the joint vote gaps on the original pilot rows.
[Verification and bound](bracket-evidence.json)

```sh
source scripts/env.sh
pilot=proof/padded-x86-nitro/response-read-pilot
python3 -B "$pilot/bracket.py" > "$WORK/bracket.json"
cmp "$WORK/bracket.json" "$pilot/bracket-evidence.json"
```

### Distribution-free bound for a split bit and a passive deadline

Fix a public integer horizon `H < u64::MAX` in nanoseconds. On a completed
exchange, the test sees whether the body read split and whether the elapsed
header delay was at most a single passive deadline `d` between zero and
`H` inclusive. The real delay may exceed `H`. The simulator for this
projection uses two independent fair bits. One selects a single or split
body read, and the other selects elapsed time zero or `H + 1`. It uses
the same rule for every deadline, real population and terminal test.

For every such deadline the simulated pair is uniform on four outcomes.
A test accepting one, two or three outcomes therefore has simulated
acceptance between 1/4 and 3/4. Its real acceptance lies between zero and
one. The two constant tests have gap zero. Consequently the absolute gap
is **at most 3/4** for any distribution of completed observations, including
arbitrary correlation between delay and splitting. This is tight for this
observation model. At a fixed deadline every simulator gives some pair
probability at most 1/4. A real law concentrated on that pair and a test
accepting exactly that pair attain a gap of at least 3/4.

The strict verifier checks the two inequalities for arbitrary integer
weights on the four outcomes and rejects a proposed ceiling of 1/2.
The probability argument above also covers real-valued weights.
The simulator emits projected observations. Applying it to live clocks,
pending runs, exact lengths or private replies requires further evidence.
[Theorem](bracket.rs) · [Verification receipt](bracket-evidence.json)

### Prospective comparison with the two-delay simulator

The [eight-launch plan](prospective-deadline.md) was committed and pushed
before acquisition. All eight Qwen exchanges completed and their signed
offers, receipts and socket journals replayed under the selected policy.
Headers arrived 1.789–1.803 seconds after the final request send. Slot 3
read 61,168 bytes and then 302 bytes. The other seven each read 61,470
bytes in one call. The enrolled platform's enclave inventory and small
huge-page allocation returned to their initial values after each run.

The specified test accepts a failure, a header later than 2.2 seconds, or
a split body read. It accepted 1 of 8 real slots. Enumerating both fair
coin outcomes of the projected simulator gives acceptance probability 0.
The observed gap is **1/8**. For this test the one-sided 95% upper
confidence bound on the mean conditional event probability over these
eight slots is **0.558** (rounded up).

Specifically, let `X_i` indicate the event and let `p_i` be its probability
given all history before slot `i`. The conditional mean of `p_i − X_i` is
zero and its conditional range has width at most one. Hoeffding's lemma
bounds its conditional exponential moment by `exp(λ²/8)`. Iterating over
the eight slots and applying Markov's inequality gives
`Pr(mean(p_i) − mean(X_i) ≥ ε) ≤ exp(−16 ε²)`. This accounts for
dependence across launches. The guarantee concerns this parent's campaign
and the preselected test. It supplies no estimate for exact clock readings,
other prompts, or an environment's adaptive terminal test.

[Public captures](prospective-trials.tar.gz) · [Per-slot measurements](prospective-evidence.json)

```sh
source scripts/env.sh
pilot=proof/padded-x86-nitro/response-read-pilot
captures=$(mktemp -d)
tar -xzf "$pilot/prospective-trials.tar.gz" -C "$captures"
python3 -B "$pilot/prospective.py" "$CLIENT" "$REBUILT_VERIFIER" "$captures" > "$captures/score.json"
cmp "$captures/score.json" "$pilot/prospective-evidence.json"
```

### Which clock the parent can observe

A fresh non-debug launch traced the original parent relay with Linux
`strace -ff -ttt -T -yy -s 0` around its normal two-way copy. The parent
connected to the enrolled VSOCK CID on port 5000. In the service-to-client
direction the first 4,674 bytes were the framed offer and the next 52 bytes
were the second flight. The next successful VSOCK receive, on that same
socket, returned 8,192 bytes beginning the response. The next TCP send
forwarded those bytes. These identifications use stream order, lengths
and the independently replayed public protocol transcript. The trace
stores byte counts without payload contents.

| First response chunk, parent relay | Value from this launch |
| --- | ---: |
| VSOCK receive entry (Unix seconds) | 1796306023.295798 |
| Time in receive syscall (seconds) | 1.880714 |
| Estimated receive exit (entry plus duration) | 1796306025.176512 |
| Next TCP send entry (Unix seconds) | 1796306025.182381 |

The trace gives about 5.869 ms from estimated receive exit to TCP send
entry on this instrumented run. This measures the order at the relay.
Tracing perturbs scheduling; the elapsed time includes that overhead.
An earlier device or readiness observation may also exist. A trusted gate
delaying only the TCP send would leave the parent-visible VSOCK return.
[Public capture with both relay traces](relay-clock-trial.tar.gz) ·
[Original relay implementation](../../../tee/nitro/src/bin/relay.rs) ·
[strace timestamp semantics](https://man7.org/linux/man-pages/man1/strace.1.html)

The parent permitted per-thread user-mode `perf_event_open` reads of CPU
cycles, reference cycles and retired instructions on a local counting loop.
Those events count the selected parent thread's work. AWS documents
isolation of enclave vCPUs and memory and a VSOCK path to the parent.
Neither those readings nor the cited platform documentation establishes a
uniform wall-clock bound for a Qwen request across scheduling and I/O.
[AWS enclave isolation](https://docs.aws.amazon.com/enclaves/latest/user/security.html) ·
[AWS parent–enclave communication](https://docs.aws.amazon.com/enclaves/latest/user/enclave-networking.html) ·
[Linux counter scope](https://man7.org/linux/man-pages/man2/perf_event_open.2.html)

### How much skew the measured header times require

Use the request-send-return to header-return clock from the previous eight
prospective trials and the two equally weighted simulator delays. This is a
separate clock comparison from the traced VSOCK call. Even the closest
hardware–simulator pair differs by **345,316,845 ns**. Consequently every
coupling of these finite laws violates a 1 µs skew budget with probability
one. The test accepting elapsed times strictly between the two simulator
delays accepts 8/8 real observations and 0/2 simulator outcomes.

The smallest skew ceiling achievable with zero exceptions on these finite
laws is **717,926,547 ns**. The fast endpoint needs half of the probability
mass. The fourth-smallest real delay is 1,791,668,371 ns, so any smaller
ceiling leaves less than half the mass within reach of the 1,073,741,824 ns
endpoint. Assigning the four fastest rows to that endpoint attains the
lower bound. The other four rows are each within 353,845,903 ns of the
2,147,483,648 ns endpoint. This argument also covers couplings that split
a row's mass. Both findings concern the named simulator and the empirical
hardware law. Other simulators and deployment laws require their own
comparison. [Real samples](prospective-evidence.json) ·
[Simulator law](bracket-evidence.json)

To replay the traced launch, extract the public capture and use the
existing native client session verifier. It checks the signed offer,
measured launch, client identity, frame transcript, receipt and cleanup,
and records the digest of each trace alongside the capture files.

```sh
source scripts/env.sh
pilot=proof/padded-x86-nitro/response-read-pilot
trial=$(mktemp -d)
tar -xzf "$pilot/relay-clock-trial.tar.gz" -C "$trial"
python3 -B proof/padded-x86-nitro/native_client_session.py replay "$REBUILT_VERIFIER" \
  314c39036023a8f351f291633ee08af6a11b6129a2b86a81c96355086f4bf25a \
  "$CLIENT" "$trial/observed" > "$trial/replay.json"
cmp "$trial/replay.json" "$pilot/relay-clock-evidence.json"
```

### Held-out test of a smoothed timing simulator

The simulator uses 27 independent fair bits per completed public observation.
Three bits select one of the eight earlier calibration rows. The remaining
24 bits shift its header delay by a uniform integer from −8,388,608 through
+8,388,607 ns. It emits the selected row's ordered body-read lengths.
The row selection preserves the calibration sample's association between
delay and read pattern. Both the construction and the eight-slot validation
protocol were fixed before the new hardware launches. [Frozen plan](heldout-plan.md)

For a deadline, each failed slot is a separate *outcome category* from a
completed exchange; all failures have the same symbol. Each completed
exchange contributes its pattern and the bit indicating whether its header
arrived by the deadline. The largest gap over all Boolean tests of those
observations is their total variation distance. For a simulated integer
interval from lo to hi inclusive, its cumulative mass is affine between
lo−1 and hi. The empirical point masses have the same form at width one.
Between adjacent endpoints of all these intervals the total variation is
a sum of absolute values of affine functions, hence convex. Checking zero
and the nonnegative endpoints therefore finds the exact maximum over all
single integer deadlines. The receipt includes the maximizing deadline,
the test's accepting outcomes and its acceptance probability on each side.

When exact times are disclosed, only simulated mass at the eight observed
validation atoms can contribute overlap with their empirical law. Even a
well-calibrated continuous or finely discretized simulator can have almost
zero overlap with eight isolated timestamps. This comparison alone cannot
estimate its exact-time distance to the underlying hardware population.
[Simulator and scoring code](heldout.py)

All eight new launches completed and replayed. Seven read the body in a
single call. Slot 2 took three reads of 8,188, 52,736 and 546 bytes. At
the worst deadline of 1,793,355,623 ns, a test accepting an on-time header
with either the single-read or that three-read pattern accepts 7/8 of
the validation slots and 453,023/1,048,576 of the simulated mass. The
maximum absolute gap is **464,481/1,048,576 (44.30%)**. The old two-delay
simulator gives **50%** on the identical validation slots and test class.
With exact times instead of a single deadline bit, the empirical gaps are
16,777,211/16,777,216 and 1 respectively. The small single-deadline
improvement leaves the deployment-wide timing guarantee open.
[Capture archive](heldout-trials.tar.gz) · [Exact witnesses](heldout-evidence.json)

```sh
source scripts/env.sh
pilot=proof/padded-x86-nitro/response-read-pilot
captures=$(mktemp -d)
tar -xzf "$pilot/heldout-trials.tar.gz" -C "$captures"
python3 -B "$pilot/heldout.py" "$CLIENT" "$REBUILT_VERIFIER" "$captures" > "$captures/score.json"
cmp "$captures/score.json" "$pilot/heldout-evidence.json"
```
