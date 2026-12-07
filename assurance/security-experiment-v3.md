# V3 bounded oblivious Qwen inference

V3 targets one authenticated request per enclave epoch, at most 64 UTF-8
prompt bytes and at most two genuine generated tokens. The initial profile
uses a public two-token budget, the pinned Qwen3-0.6B checkpoint and a trusted
client. The objective is to run the **same public work and memory-address
schedule** for every admitted prompt while returning its genuine private
answer. The target requires hiding exact response length, prompt length,
token IDs, token count, EOS and private status. The previous length-disclosure game and its
receipts are archived. [Historical target](security-experiment-v3-length-archived.md)

### Instruction-count security model

An alternative experiment gives the host a cumulative count of retired
user instructions at each observation. The host can choose its next action
or stop after any observation. The readiness and receive bits remain public,
and the first qualified receipt is stamped with the current instruction
count. Only the addressed recipient receives decoded bytes. The experiment
abstracts away wall time, PCs, memory addresses, kernel execution, and
Linux descriptor inspections. [Observation and recipient semantics](../proof/v3-oblivious-inference/instruction_count_game.rs)

The two-arm application theorem now connects the deployed protocol model, both attested Noise handshakes, the four encrypted packets and the joined host/guest instruction counter. It compares a common adaptive host, environment and test on each arm, including runs that stop before a receipt. To obtain a numerical deployment guarantee, the remaining terms need bounds for the mass of physical source histories outside the matched handshake distribution, discrepancies in the ideal stopped observations, the cryptographic primitive advantages and the mass of executions with an uncertified count interval. Sampled hardware executions can validate individual intervals. Their number alone supplies no probability bound over all reached paths. [Application theorem and outstanding terms](../proof/v3-attested-key-law/README.md#physical-application-comparison) · [Native counts at reached observations](../proof/v3-oblivious-inference/joined-physical-receipt.md#from-physical-stops-to-the-application-counter)

For the prepared-caller deployment, private application accounting starts after the detached caller signals readiness and before the launcher reads the request. Docker startup may take any number of instructions determined by public setup and its randomness. The host keeps the setup transcript and can adapt its later actions to it. An absolute counter carries the observed opening value forward, including into the first receipt stamp. The setup assumption covers any process or configuration state carried into the exchange. The attached-caller fixture starts Docker inside the request path and therefore still charges its CLI there. [Prepared caller boundary](../proof/v3-oblivious-inference/private_ingress_hardware.py) · [Host observations and counter evidence](../proof/v3-oblivious-inference/private-completion-host-scope.md)

For the joined release, the two preregistered Nitro attempts drew one refused and one admitted request after readiness. The detached wrapper and caller retired exactly 9,347 user instructions through the signed receipt in each. The launcher tree was measured separately and its intervals overlap. In the compiled service, a successfully initialized worker completes the fixed 262-round generation before the service seals its reply. The derived price for that ordinary call is 2,015,148,178,841 user instructions. At a stop inside the generator, the physical count theorem reconstructs the executed prefix from its native cursor. Equality of adaptive count histories also requires that the deployed scheduler realize the modeled instruction grants and that other included work have a common price. [Stopped retirement](../proof/v3-oblivious-inference/joined-physical-receipt.md#stops-before-completion) [Joined qualification and host intervals](../proof/v3-oblivious-inference/joined-service-random-fixture/README.md) · [Compiled generator and completion cut](../proof/v3-oblivious-inference/joined-service-response.md)

The `--input-at-proxy` prepared variant also defers the fixture read until both guests have been provisioned and the service-proxy thread has signaled its Linux TID. Its measured birth cut precedes that signal. A verified host birth sweep can therefore open the accounting window before input acquisition, including the remaining wait and all subsequent launcher work. The qualifier's fixture name is public. Both-guest retirement and the joint distribution of public setup and surviving state remain deployment obligations. [Launch order](../proof/v3-oblivious-inference/recipient_pair_host.py) · [Input order regression](../proof/v3-oblivious-inference/test_prepared_completion_caller.py)

The late-opening profile forwards the four public outer handshake flights before the launcher makes the record available. It can connect to the service before starting the proxy and select the synthetic fixture with a fresh bit at the opening. Under the independent fair-bit model, a finite-law proof derives identical distributions of the reached setup transcript and surviving state in the two fixture strata. The joint table also retains setups that stop before the draw. On two separately named, signed hardware runs, the late opening bounded launcher plus detached caller retirement through the first qualified receipt at [2,045,905, 3,462,214] for admitted and [2,043,090, 3,571,123] for refused. The two guest domains are additional. [Late hardware cuts](../proof/v3-oblivious-inference/late-input-opening-fixture/README.md) · [Selection and aborts](../proof/v3-oblivious-inference/random-opening-fixture.md)

The instruction-quota adapter checks whether both selected guest workers can reach their proposed counts at one common cut in an ordered ISA trace. It preserves instruction and data prefixes for the enrolled tokenizer and generation stages. Applying it at a deployed stop requires evidence of that common boundary and accounting for all other observed tasks. Under both conditions, public grants reconstruct the workers' count contribution. The remaining distinguishing bound includes the joint count-free wire, readiness and receipt experiment and the probability of a first reached count-prediction failure in each arm. [Common guest cut](../proof/v3-oblivious-inference/joint_isa_grants.rs) · [Stopped count reduction](../proof/v3-oblivious-inference/seeded-wire-count.md)

For an isolated application driven by a public instruction schedule, Verus
proves equal stopped histories and exactly zero distinguishing advantage.
The native refinement has a separate obligation at each reached observation.
It must account for the instructions actually executed since the previous
observation, including callees, and show that the count charged to each
component agrees with the public schedule. Counting elapsed nanoseconds or counting
only completed invocations cannot establish that condition. [Stopped-history
and weighted application theorems](../proof/v3-oblivious-inference/instruction_count_game.rs)

Two signed Nitro executions now cover private submission through addressed recipient exit, one for an admitted public fixture and one for a refused public fixture. The enrolled origin binds each completion to a fresh caller challenge, its epoch and the authenticated service offer. Their launcher PMU records cover 48 host task lifetimes per execution. The instruction-count game still needs the two guests' work and the count at the first qualified receipt, including executions stopped before completion. The measured-host theorem bounds distinguishing advantage by the probability of a reached guest-refinement failure or host-count prediction error. The two samples supply no deployment-wide bound on that probability. [Signed private pair](../proof/v3-oblivious-inference/private-completion-fixture/README.md) · [Adaptive host and guest count obligations](../proof/v3-oblivious-inference/retirement-calendar.md#public-host-computation-at-adaptive-stops)

The deployed stack-wire tokenizer costs 12,430,470,217 application instructions plus 800 libc calls per complete qualified preparation. For the same loader class, a shared sequence of per-task instruction grants determines equal tokenizer retirement at intermediate observations. Before the ordered-batch call, symbolic execution also establishes identical instruction and data addresses for arbitrary contents of the 65-byte input. Applying the result to a signed exchange requires relating the actual task grants and concurrent work to the host's public history. [Deployed tokenizer](../proof/v3-oblivious-inference/canonical-prepare-avx2.md) · [Grant coupling](../proof/v3-oblivious-inference/tokenizer_grant_coupling.rs)

The signed serial-proxy fixture brackets the first receipt using the final request byte and the first response byte. Its admitted launcher interval is [35,641,266, 78,079,659] user instructions after input opening. Its refused interval is [35,647,270, 78,054,750]. Switching the inner relay to native code reduced these interval widths from 42,438,393 to 1,745,505 instructions for admission and from 42,407,480 to 1,734,675 for refusal. The native bodies account for 240,070 and 240,030 instructions over the completed exchange. The 40-instruction difference follows from one extra byte of public service-offer length. [Signed serial fixture](../proof/v3-oblivious-inference/serial-service-fixture/README.md) · [Signed native pair](../proof/v3-oblivious-inference/native-serial-service-fixture/README.md) · [Native relay](../proof/v3-oblivious-inference/native-serial-service.md)

The deployed application proof remains open. On the checked worker-first schedule the direct-frame client publishes the authenticated response in its original slot. The resumed coordinator latches it and the dispatcher sends its one-byte notification. The selected client total through dispatcher return is 12,430,574,765 instructions for the registered runtime class, plus separately counted work by other tasks. Guest runtime probes corroborate the stack, guard and libc classes for two executions. Extending this result requires connecting socket acceptance to the actual observer receipt and relating the counts and receipt histories at every adaptive stop across processors, tasks and grants. [Worker through dispatcher](../proof/v3-oblivious-inference/peer-publication-cutoff.md) · [Guest runtime evidence](../proof/v3-oblivious-inference/worker-runtime-census/README.md)

The public fixture enrollment puts the client, private pipe and addressed recipient in a single measured guest. Qwen runs in a separately measured guest. The parent chooses a public fixture and a fresh challenge. It receives a signed completion document after the recipient acknowledges the slots and exits. The host can observe the document's signed timestamp, arrival, size and absence. The ordinary slot validator takes 27,766 instructions on this origin. The whole successful callback takes 27,830 or 27,833 depending on the public selector. [Receipt binding and issuer order](../proof/v3-oblivious-inference/recipient-endpoint-binding.md) · [Compiled callback](../proof/v3-oblivious-inference/recipient-slot-count.md)

In two signed runs with the inline ciphertext buffer, the host task tree retired 6,943,797 and 7,020,072 instructions between the exchange cuts for the admitted and refused public fixtures. The host counters exclude guest execution. Independent schedules and the two public selectors leave the private-input comparison open. [Signed exchanges, counts and guest floors](../proof/v3-oblivious-inference/stack-response-wire.md)

The private-ingress enrollment accepts an encrypted 65-byte client record at one public operation. Both public test records completed under this enrollment in separate Nitro guest pairs. The archived origin and service offers authenticate their challenges and guest identities. The enrolled caller decrypted a successful fixed-width status in each run. The development host supplied the synthetic input and ran the caller. The addressed recipient now validates the slots and acknowledges them in 27,784 instructions on the accepted path for arbitrary contents at the checked layout. The new endpoint returns an encrypted status with no independently signed completion linking the two guests. [Hardware archive and replay](../proof/v3-oblivious-inference/private-ingress-fixture/README.md) · [Slot validation and count](../proof/v3-oblivious-inference/private-ingress-candidate.md)

The first recipient image repeatedly polled for client and gate exit. Each pending poll added 42 wrapper instructions. The second image acquires a pidfd for each child and blocks until it can reap that child. The two constructors and the two successful wait wrappers execute 206 instructions when both polls return uninterrupted with time remaining. Signal interruptions, deadline checks and library callees have separate costs. The guest also commits its actual service challenge and exact offer into the completion receipt, allowing replay to identify both signed enclave lifetimes. [Compiled waits](../proof/v3-oblivious-inference/recipient-process-wait.md) · [Service-bound receipts](../proof/v3-oblivious-inference/recipient-pair.md)

On the enrolled service, the ordinary Qwen generation caller retires
1,552,495,259 instructions for the public nonempty cache and 151,936-word
logits buffer. It executes 262 step calls and a fixed scan of the remaining
151,935 logits in each round. The native checker propagates private values
through branch flags and address registers. This count includes the call
instructions and excludes all instructions retired by their callees. The
enrolled service and v4 client also have value-independent branch and
address schedules inside the checked AVX2 ChaCha20 block routines at common
public block counts and buffer placement. [Generation caller audit](../proof/v3-oblivious-inference/check_exchange_service.py)
· [ChaCha20 block audit](../proof/v3-oblivious-inference/check_chacha_count.py)

For the attention caller, the enrolled service takes equal branches and
uses equal data addresses for private tensor values at the same public
layout, up to return or entry into a bounds panic. The cache lookup takes
20 instructions on the valid initialized-record path. On the ordinary
BF16 path the enrolled `Decoder::step` caller executes 4,588,018 of its own
instructions per position across 28 layers. The generation and step callers
together execute 2,754,555,975 instructions across 262 positions. The
count proof permits observation inside an individual step and separates
the work inside its callees. Adding the audited embedding, matrix, normalization
and non-attention scalar routines brings the per-position subtotal to
7,571,493,898 instructions and the generation subtotal to 1,985,283,896,535.
With attention, scalar routines and the step's libc calls included, position
`r` (starting at zero) costs `7,571,956,284 + 863,296 × (r+1)`. The actual
producer lives at a 16-byte-aligned stack address and its activation buffer
starts 104 bytes later. The complete 262 step invocations therefore cost
2,013,595,683,496 instructions. The generation caller and its five direct memory resets bring the total to
2,015,148,178,841. The cache and logits buffers come from separate large musl allocations with 16-byte-aligned results. Their three resets cost 14 instructions each. The two scratch resets cost 22 each. The game admits cuts inside all five calls.
[Generator reset provenance and costs](../proof/v3-oblivious-inference/check_generate_resets.py)
[Producer placement through the worker thread](../proof/v3-oblivious-inference/check_decoder_placement.py)
· [Compiled attention and step cost](../proof/v3-oblivious-inference/check_enrolled_attention_progress.py)
· [BF16 caller audit](../proof/v3-oblivious-inference/check_enrolled_layers.py)
· [Attention caller](../proof/v3-oblivious-inference/check_enrolled_attention.py)
· [Enrolled cache and scalar helpers](../proof/v3-oblivious-inference/check_enrolled_step_helpers.py)

Both direct-frame client entry points call the same canonical tokenizer on
a fixed 65-byte record. From entry through return, its own machine code and
its application callees retire 12,430,470,217 instructions for accepted,
malformed, and overlength records. The total includes 261 added-token scans
and the fixed BPE reduction. The remaining 800 calls are 262 copies and 538 zero fills. Each address
is a fixed offset from the preparation stack or its output buffer. Their
additional instruction count depends on public buffer placement and libc
dispatch state. The game accounts for the tokenizer across
observations taken during a call. [Tokenizer count checker](../proof/v3-oblivious-inference/check_tokenizer_instruction_count.py)
· [Canonical record and refusal path](../proof/v3-oblivious-inference/check_refused_records.py)
· [Ordered libc schedule](../proof/v3-oblivious-inference/check_tokenizer_libc_schedule.py)
· [Linked libc control and address audit](../proof/v3-oblivious-inference/check_tokenizer_libc.py).

Both enrolled binaries also match the 1,712-instruction Poly1305 final
reduction. Comparing two arbitrary 16-byte tags takes 177 instructions
through the acceptance branch. A mismatch takes another 89 user instructions.
A match takes 95 plus the returning ChaCha stream transform. The block
schedule also covers the canonical request, response and handshake payload
widths. [Canonical Poly1305 schedules](../proof/v3-oblivious-inference/check_poly1305_schedule.py)
· [Poly1305 native proof and replay](../proof/v3-oblivious-inference/check_poly1305_count.py)

The count ledger also covers windows inside Snow's complete ChaChaPoly
provider, including key setup, sealing or opening, and the linked memory
routines. For an eight-byte-aligned service output, sealing a request takes
12,847 instructions. Opening it takes 13,022 on a tag match and 8,843 on
a mismatch. The model keeps the authentication result and output alignment
in each call's schedule. For fixed-width transport, the native wrapper adds
156 instructions on a successful send, 172 on an authenticated open and
159 on an authentication failure. The ledger follows the direction bit and
distinguishes stale, failed, short and rejected routes. An aligned service
request open therefore accounts for 13,194 instructions on a match and
9,002 on a mismatch before adding the codec and workspace callees. From
transport entry through return, an authentic service request costs
38,781–38,836 instructions across all public buffer alignments. Failed
authentication costs 10,530–10,585. Sealing the ordinary response costs
6,170–6,232. The enrolled sender passes a 26-byte record both for the
genuine result and the masked sentinel. [Codec and caller replay](../proof/v3-oblivious-inference/noise-transport-count.md)
· [Provider cost ledger](../proof/v3-oblivious-inference/aead_instruction_count.rs)
· [Native provider replay](../proof/v3-oblivious-inference/check_noise_aead_count.py).

At each observation the native refinement adds the counts for the 17-byte
frame writer, the supervised service worker, the generation and step callers,
the gated recipient, and all remaining work. Adjacent intervals of the generation caller sum to its executed
prefix, including a stop inside a logits scan. The recipient's cost depends
on how its writes complete. With one complete write its checked interval,
from gate selection through exit, costs 46,107,129 instructions. Each
interruption adds 7 and each positive short write adds 14. [Generation
intervals](../proof/v3-oblivious-inference/generate_instruction_count.rs)
· [Recipient cost model](../proof/v3-oblivious-inference/sidecar_instruction_count.rs)

The worker contribution includes its wire codecs, request copy, two ID
wipes, floating-point setup, cancellation callback, and the ordinary
deadline check through the clock wrapper. On a successful array-channel
exchange with a cached cancellation result and a retained receiver
reference, they total 10,655 instructions when the cached musl vDSO dispatcher
succeeds. A direct syscall dispatch adds nine instructions to that total and a
vDSO fallback to a syscall adds fourteen. If the sole channel slot is already
ready, the first receive CAS succeeds and the waker is empty, the receive and
both payload copies add 156 instructions. The vDSO-success total including
that receive is 10,811. On this path the worker enters ten direct callees.
Including generation, its complete entry-to-return count is
2,015,148,189,652 plus the instructions inside the selected vDSO provider.
The corresponding cached-null syscall dispatch costs 2,015,148,189,661
user instructions if that dispatch is reached. Either value of the cancellation
bit takes the same path through the callback. Counts use one instruction
per completed REP string operation. Other channel schedules, the vDSO body,
and initialization of an uncached waiter require separate accounting.
[Worker cost rows](../proof/v3-oblivious-inference/worker_instruction_count.rs)
· [Binary route checker](../proof/v3-oblivious-inference/check_exchange_worker_count.py)

The original enrolled recipient has a reproducible four-instruction difference on
a closed output pipe. Two syntactically valid frames with the same positive
gate decode to an empty answer and a two-byte answer respectively. Linux
completes the empty write and returns `EPIPE` for the two-byte write.
The latter takes 46,107,133 instructions through exit. This check establishes
reachability at the recipient's frame interface. End-to-end reachability of
both frames from authenticated Qwen requests is a separate obligation.
[Pinned binary regression](../proof/v3-oblivious-inference/check_sidecar_gate.py)

A separately built recipient candidate removes that difference. It takes
the same terminal instruction path for a complete write, a hard error or
an oversized return. A first terminal return costs 46,107,135 instructions
from gate entry through exit. Each interruption adds 5 and each positive
short write adds 16. The number and class of retries still matter.
The count experiment fixes the recipient version before the epoch. For
two first writes that both terminate, every common instruction interval
has the same cost in this candidate, including when their results differ.
Build with `build_addressed_exit.sh STAGE DEST --balanced-receipt-gate`.
The v5 profile enrolls the distinct recipient digest. Separate signed genuine
and cover Nitro epochs both delivered the three-byte answer `2 +` with one
complete terminal write. Host-side replay of the genuine run identified
six adapter tasks, three client tasks and one recipient process. These
records use a single physical host. [Signed genuine replay](../proof/v3-oblivious-inference/framed-recipient-fixture/standalone-loopback-v5/join.json)
· [Cover replay](../proof/v3-oblivious-inference/framed-recipient-fixture/balanced-admitted-cover/replay.json)
· [Candidate binary checker](../proof/v3-oblivious-inference/check_balanced_sidecar.py)

In v6 the publication adapter holds the output width in native storage
through the returning write. Signed genuine and refused-cover epochs both
executed 21 instructions to read and check EOF, 6 to check eligibility,
and 9 to publish. The addressed recipient received three bytes in one run
and zero in the other. Both recipient gates cost 46,107,135 instructions.
V6 then reads the published width into Python for its report. That read
and subsequent report processing are still in scope when observations
continue after publication. [Signed genuine epoch](../proof/v3-oblivious-inference/framed-recipient-fixture/standalone-loopback-v6/join.json)
· [Signed refused epoch](../proof/v3-oblivious-inference/framed-recipient-fixture/native-stage-refused-cover/replay.json)
· [Native and Python boundary](../proof/v3-oblivious-inference/native-closed-stage.md).

The count experiment includes user instructions of the enrolled service,
client, recipient and application adapter. A task identity includes its
execution domain, thread ID and birth, so reuse of a numeric thread ID is
unambiguous. The retirement ledger sums runs across these threads and
derives residual work from the runs. Its stopped-history theorem allows
different interleavings if the aggregate count agrees at every reached
observation. The physical refinement still needs a complete task registry
and a faithful retirement stream or equivalent static proof for the epoch.
[Thread accounting and stopped-history proof](../proof/v3-oblivious-inference/retired_epoch.rs)

The service-bound experiment can identify the two guest domains before assigning any per-task roles. Every user-mode run in either domain contributes to the physical total, including bootstrap tasks and new threads. A supplied host run needs a birth-qualified creator chain to an enrolled or independently identified background root. An unresolved creator makes the total undefined. Verus connects the resulting total to the count game at each matched observation. This removes trust in a guest thread allowlist. It still requires a faithful retirement stream, trusted attribution of a run to its domain and evidence for any public schedule. [Domain and task-scope proof](../proof/v3-oblivious-inference/two_guest_retirement.rs) · [Signed domain replay](../proof/v3-oblivious-inference/check_two_guest_scope.py)

The enrolled genuine request handler, its 65-byte record erasure, and its 1,052-byte request mask contribute an ordered sequence of 4,982 user instructions on ordinary successful completion. The native replay checks every instruction address against the table used by Verus. At a proposed observation, the retirement proof checks each client user run against its instruction addresses and projects the three function ranges in retirement order. Matching a slice of the enrolled sequence derives the client count at that cut. A second execution at the same local offsets has the same projected sequence even if other tasks interleave. Scope requires faithful client PCs normalized to the enrolled ELF and the ordinary return conditions. The hardware receipts alone do not establish which offset an adversarial stop reaches. [Native caller and callee evidence](../proof/v3-oblivious-inference/genuine-request-count.md) · [Window theorem](../proof/v3-oblivious-inference/genuine_window.rs) · [Application retirement proof](../proof/v3-oblivious-inference/retired_epoch.rs)

There are 14 call instructions in that sequence whose callee bodies are accounted for separately. Each has a unique position. If a faithful trace from invocation entry identifies one as the last retired instruction in the three function ranges, Verus derives the local subtotal without assuming that both executions made equal progress. For example, the input read begins after 35 such instructions, checkpoint coordination after 1,154, and frame writing after 3,012. Work already performed inside those callees remains part of the whole-application count. [Call positions checked against the executable](../proof/v3-oblivious-inference/genuine_pc_table.rs) · [Observed call-site theorem](../proof/v3-oblivious-inference/retired_epoch.rs)

In the enrolled client the input reader runs before the first checkpoint thread starts. Its ordinary 65-byte read uses glibc's single-thread path. The caller and input-reader contributions together reach 92 instructions at syscall submission and 152 when that read returns, before tokenization starts. These two numbers exclude the interiors of earlier callees. They hold for either private record at the specified cuts. [Origin, pipe and client replay](../proof/v3-oblivious-inference/preloaded-guest-pipe.md) · [Composed input cut](../proof/v3-oblivious-inference/retired_epoch.rs)

On a failed input read, the reader itself calls the same 66-instruction destructor used by the successful caller. The compiled leaf keeps its incoming return address at the top of the stack. The application ledger uses that address to charge the failed-read wipe to the reader exactly once. If the first syscall returns EOF, the caller and reader subtotal reaches 204. A terminal errno on the first syscall gives 239 or 247 depending on whether Rust installs its errno table. Premature EOF is a separate fault case from the ordinary fully published guest pipe. [Reader error and cleanup paths](../proof/v3-oblivious-inference/genuine-eof.md) · [Native helper ownership](../proof/v3-oblivious-inference/check_genuine_request_cleanup.py)

For a complete premature-EOF return, the caller and input reader together contribute **2,085 + 61k** user instructions if the release wait succeeds, or **2,096 + 61k** if it returns an error. Here `k` is the number of positive short reads before EOF, with zero through 64 possible in the modeled truncated stream. All three verified routes through the caller share the first 35 instruction addresses. The formulas assume returning cleanup calls and exclude the interiors of the wait and other separately called routines. Equal truncation lengths can have different counts if their syscall fragmentation differs. [EOF native replay](../proof/v3-oblivious-inference/genuine-eof.md) · [EOF composition](../proof/v3-oblivious-inference/retired_epoch.rs)

The two signed fixture offers both select a response limit of 16 bytes. Under successful worker allocation and uncontended checkpoint publication, the backing buffer returned to the client has 26 initialized bytes and capacity 26, including when the private logical length is smaller. The worker's qualifier takes 103 instructions on the checked route. Later in the recipient guest, the nine protected frames account for 1,845 user instructions in the two endpoints' socket methods under ordinary uninterrupted transfers and the verified libc state conditions. Worker scheduling, cryptography and attestation processing outside those methods need separate accounting. [Response backing and worker qualifier](../proof/v3-oblivious-inference/genuine-request-count.md) · [Protected transfer](../proof/v3-oblivious-inference/recipient-ack-io.md)

Each 1,052-byte wipe has seven instruction addresses, each visited 263 times. A stopped client at a known wipe address therefore has 263 possible local offsets spaced seven instructions apart. The pre-instruction value of RCX in the first wipe or RAX in the second selects the exact offset. Verus derives the counter from the zero initialization and four-byte increment, distinguishes a stop before the instruction from one after retirement, and connects both to the client subtotal. This uses a faithful task-specific PC and register sample. The current signed completion does not contain such a sample. [Native replay and loop positions](../proof/v3-oblivious-inference/genuine-wipe-counters.md) · [Stopped application accounting](../proof/v3-oblivious-inference/retired_epoch.rs)

The client has a separate certificate for native startup from ELF entry through the instruction before its first CPU feature query. Its reachable control-flow graph has 201 instruction addresses. Under matching exec mappings, public stack and asynchronous events, the client has no way to access its private stdin bytes in this interval. The positive result after authentication is more quantitative. From the successful session return through the call to the genuine handler, the application theorem orders the two instruction sequences on the same client task and charges every instruction to one component. For a 12-digit checkpoint deadline in a later second than the release time, entry contributes 273 instructions. Together the entry, caller and reader reach 365 at input syscall submission and 425 at successful read return. Six external call interiors in entry and the earlier external callees in the handler remain separate. Native replay verifies all 22 public deadline classes and rejects moving a caller instruction before its dispatch while preserving the individual sequences and counts. [Startup assumptions](../proof/v3-oblivious-inference/client-bootstrap.md) · [Public deadline costs](../proof/v3-oblivious-inference/genuine-request-count.md) · [Joined PC replay](../proof/v3-oblivious-inference/check_entry_schedule.py)

A separately measured diagnostic followed the unchanged client from exec through successful service authentication to its first private read on both public fixtures. Each signed report has the same ordered 73 syscall records, ending at an unresumed 65-byte read from the original sealed pipe. Both runs verified against fresh caller challenges and independent signed service offers. This supplies evidence about two instrumented executions. General ordinary-client instruction counts at intermediate stops still require transitive code and environmental coupling. [Hardware evidence and scope](../proof/v3-oblivious-inference/client-bootstrap.md#successful-authentication-on-nitro)

Within the successful authenticated entry, the two session copies follow fixed instruction and relative-address sequences for arbitrary session bytes once the public glibc implementation and tuning class are fixed. The release-clock count also depends on its public dispatch slot, mapped CPU alternative and any retries. All six callee interiors now compose in one native replay. From the authenticated return through the CALL to the genuine handler it executes 1,831 user instructions on the qualified SSE2, stable-clock, one-node allocator path, or 1,845 when the allocator key comparison triggers an empty-bin check. The checker verifies the instruction and data-address schedule for symbolic session bytes in each class. The remaining deployment obligation is to justify the runtime class or cover the alternatives at the allowed stops. [Complete client entry and premises](../proof/v3-oblivious-inference/genuine-request-count.md#continuous-authenticated-entry-replay)

On the ordinary successful 65-byte read, the authenticated client reaches the genuine tokenizer on a checked instruction and address schedule for arbitrary record bytes. The completed tokenizer costs 12,430,518,553 user instructions with the enrolled scalar SSE2 functions and 12,430,503,833 with the qualified AVX2 functions. Both totals include all 800 libc calls. After the tokenizer returns, 864 more client instructions erase the input scratch and reach the first pending release sleep. Applying these costs at an adaptive observation requires the actual task progress and the work of the other included tasks at that observation. [Record handoff](../proof/v3-oblivious-inference/authenticated-first-read.md) · [Scalar tokenizer](../proof/v3-oblivious-inference/canonical-prepare-count.md) · [AVX2 tokenizer](../proof/v3-oblivious-inference/canonical-prepare-avx2.md) · [Release cut](../proof/v3-oblivious-inference/prepare-release-count.md)

During the 832 client instructions that erase private scratch, a public simulator reproduces the full cleanup transcript for finite, adaptively selected instruction grants. Its transcript includes relative client data addresses and widths, the next instruction, cumulative bytes cleared, and each round’s instruction count with the publicly accounted work of other tasks. Qualification of the observer remains consequential. In 96 local runs of the pinned binary, the startup probe enforced all 512 chosen boundaries in its 11-instruction entry stub, while the measured hardware counter differed from the instruction grant at every active boundary. The later enrolled path through the first checkpoint worker's construction now has a conditional native count and checked payload handoff. [Cleanup proof and assumptions](../proof/v3-oblivious-inference/prepare-release-count.md) · [Startup counter experiment](../proof/v3-oblivious-inference/startup-count-grants.md) · [Checkpoint worker boundary](../proof/v3-oblivious-inference/checkpoint-worker-entry.md)

The cumulative count can also be observed directly from complete per-task user-instruction records. On captures with validated stage windows, this observer agrees with the staged observer on the successor state, public view and addressed output. Under checked releases and enforced aggregate grants it refines the same ideal application at adaptive stops, and can enroll a new thread with zero initial credit. This route requires complete and faithful per-task counts, an enrolled scope, and justification of the scheduler's grants. [Aggregate count model](../proof/v3-oblivious-inference/retirement-calendar.md#counting-a-complete-stream-of-task-runs-directly)

For the enrolled native checkpoint client in the qualified scalar configuration, the proof now follows the first worker through its successful creation. It covers the fresh loader lookup and its caught error, verifies the requested stack, TLS and genuine worker closure at `clone3`, and accounts for the first 34 parent instructions and six child instructions at any interleaving. The post-birth address replay and memory proof establish disjoint access by those two bounded paths. On the cached lookup miss with a fresh worker arena and alternate signal stack disabled, the child also reaches the genuine Rust closure with identical instruction and addressed memory traces for admitted and refused inputs. Restartable-sequence registration adds 29 startup instructions to both. A joint capture can stop either sibling anywhere before the parent's next thread-creation call and the child's first callback instruction. The completed client subtotal is 12,430,533,077 instructions, or 12,430,533,106 with registration enabled. The next 894 parent instructions include a successful second clone for the notification dispatcher. The proof distinguishes the two newborn lifetimes, includes the first worker at any covered position, and charges the second clone only once. When the first worker stays parked and the dispatcher runs first, the new thread also sets and verifies CPU affinity and issues its release-timer read. This adds 3,262 instructions after its trampoline, or 3,291 with restartable-sequence registration. The dispatcher can consume a public expiration and return on the checked empty or published latch paths. Concurrent runtime initialization, the worker’s service exchange and deployed scheduling remain open. [Dispatcher-first replay](../proof/v3-oblivious-inference/notification-start.md) [Notification birth and physical count](../proof/v3-oblivious-inference/notification_birth.rs) [Worker birth and count](../proof/v3-oblivious-inference/checkpoint-worker-clone.md)

The terminal counter proof partitions a captured interval into its two guest subtotals and a host subtotal. Each measured host task has its own pinned user-mode event, started at its initial stop and read at its kernel exit event. The proof requires one non-multiplexed reading per covered lifetime and faithful hardware readings. It derives the host subtotal across arbitrary interleavings, including TID reuse. Terminal readings cover a complete interval; intermediate observations still need interval-specific evidence. [Terminal partition](../proof/v3-oblivious-inference/host_counter_partition.rs) · [Host counter replay](../proof/v3-oblivious-inference/host_task_lifecycle.py)

The enrolled admitted and refused hardware runs each produced 28 terminal host task readings. The admitted run recorded 94,751,230,944 retired user instructions and the refused run recorded 94,747,553,278. The root process accounts for 3,680,780 of the 3,677,666 additional instructions in the admitted run. The public fixture selector and execution conditions differed, so these measurements alone cannot attribute the difference to private input. [Paired replay and scope](../proof/v3-oblivious-inference/host-task-lifecycle.md) · [Machine-readable comparison](../proof/v3-oblivious-inference/recipient-pair-v2-fixture/counted-host-comparison.json)

The lifecycle capture provides bounds even before terminal exit. At any recorded transition, the sum of stopped tasks' final readings is a lower bound. The sum over all started tasks is an upper bound. Their difference is the sum of the final readings for tasks still active. Verus derives both bounds from task membership, trace order and the monotonicity of retirement. In the refused capture after event 146, the prefix lies between 91,096,081,925 and 94,747,553,278 host instructions. By event 149 both bounds are 94,747,553,278. These are positions in the host collector's event sequence. Connecting a guest receipt or an adversarial observation to one of those positions is a separate step. [Prefix theorem](../proof/v3-oblivious-inference/host_counter_prefix.rs) · [Replay bounds from raw events](../proof/v3-oblivious-inference/host_counter_prefix.py)

A separate non-debug diagnostic EIF using the same guest kernel tried to open the pinned hardware retired-instruction event in both per-task and per-CPU modes. Its signed result reported CPUID leaf 0x0a EAX equal to zero and ENOENT at both opens. Neither measurement reached its test loop. The host exposes this hardware event. On the measured guest platform the static guest instruction ledgers remain necessary unless an alternative counting method is established. [Signed guest counter result](../proof/v3-oblivious-inference/guest-counter-fixture/replay.json) · [Diagnostic and reproduction](../proof/v3-oblivious-inference/guest-counter-fixture/README.md)

A native whole-epoch count certificate remains open. It must also cover authentication, I/O retries, failures,
startup and cleanup wherever they lie inside that boundary. On the current
implementation, clock and syscall outcomes can select executed paths even
when the observer sees only instruction counts. An architectural memory
trace would additionally expose the order, widths and addresses of
accesses. The count-only theorem does not grant the host that observation.

### Wall-clock security model

**The active proof target permits notification-receipt time.** In addition
to the existing readiness bit, the simulator may receive the exact local
monotonic timestamp when the receiver first observes the matching one-byte
readiness notification for this epoch. A zero readiness bit also qualifies.
The event is disclosed once, at receipt. A stopped prefix before receipt
contains no timestamp. This uses the receiver's `readiness.observed_ns`
clock sample immediately after the datagram read.

**The deployment proof remains open.** The joint proof covers a host that
interleaves actions with recipient reads and stops after any prefix, including
a partial answer. For a closed decoder stream, the proof derives the visible
bytes from the authenticated record, the receipt gate, and the number of
bytes accepted by the writer. Each successful recipient read advances the
ideal queue by the number of bytes returned. A recipient can read bytes
already copied by a pending staging write while the stage still holds its
writer open. For matching pending probes, matching errors, or zero-width
reads, the joint proof derives the reply without a descriptor-lifetime
premise. It still requires the public host observations to match at that
stop. [Joint game](../proof/v3-oblivious-inference/withheld_guard_joint.rs)
and [publication proof](../proof/v3-oblivious-inference/closed_publication_joint.rs).

Applying the theorem to a deployment requires one causal law for public host
observations, kernel returns, and writer lifetimes across those adaptive
actions. The current hardware pairs measure individual completed runs.
They give no upper bound on the probability of an uncovered history under
arbitrary host actions. The unconditional distinguishing-advantage bound
therefore remains 1. Client-endpoint ownership also needs an enforced trust
boundary throughout the epoch. [Client observation and placement](../proof/v3-oblivious-inference/trusted-client-observer.md).

In the direct-frame profile, the private frame writer offers
the same address and width after the same kernel returns for any two
17-byte frame values. An ordinary full transfer takes seven user
instructions in the writer. A positive short return adds twelve, and a
returned interruption adds six. At any modeled copy boundary, an incomplete
frame releases zero answer bytes. A subsequent recipient read can receive
only the corresponding slice of the authorized answer. The instruction
counts exclude kernel and signal-handler execution. [Native tokenizer check](../proof/v3-oblivious-inference/check_framed_tokenizer.py)
· [Frame writer proof](../proof/v3-oblivious-inference/postcut_decode.rs)
· [Frame-to-recipient proof](../proof/v3-oblivious-inference/closed_publication_joint.rs)
· [Signed admitted hardware pair](../proof/v3-oblivious-inference/framed-recipient-fixture/direct-admitted/pair.json).

**The working profile assumes a trusted epoch supervisor exclusively controls
the notification endpoints, publication timer and addressed writer.** From
enrollment through teardown, only its designated publisher may set the
publication deadline and only its designated writer may write or close the
writer end for the enrolled address. At enrollment the queue is empty. Through
teardown only the enrolled dispatcher can enqueue its one notification,
and only the enrolled receiver can remove it. Any successful receive
therefore identifies the dispatcher at that prefix, including a host
stop immediately after receipt. Ownership adds no permitted leakage.
The proof still accounts for admission, failure, exact timing, and all
other visible effects. Applying this profile to Linux requires evidence
that the deployment enforces ownership for the whole epoch.
The real and ideal enqueue times can differ when the event order gives
the same receipt outcome and the other visible observations match. A
public queue probe between the two enqueues can distinguish the runs
even if their eventual receipt timestamps agree.
[Supervisor ownership assumption](../proof/v3-oblivious-inference/isolated-application.md#epoch-supervisor-ownership) · [Exclusive-channel proof](../proof/v3-oblivious-inference/isolated-application.md#exclusive-notification-channel) · [Send timing and queue probes](../proof/v3-oblivious-inference/isolated-application.md#send-timing-under-exclusive-ownership)

The socket-based joined cover has a full-view distinguisher whenever the
host can attribute socket sends to the enrolled notification receiver.
At a chosen stop, the environment tests whether it received a private
answer without seeing that thread send. In the genuine arm this happens
with the genuine answer probability. In this cover it is impossible,
because delivery follows the receiver’s successful datagram send. This
gives a lower bound against this particular cover, even if it sometimes
withholds the answer. The deployment-wide numerical upper bound remains 1.
[Stopped joint test and native control](../proof/v3-oblivious-inference/isolated-application.md#socket-send-by-the-enrolled-receiver)

The direct joined handoff uses a single-consumer slot under the existing
supervisor ownership assumption. The frozen record can reach the decoder
without a receiver socket send. On these two observations alone the exact
gap becomes the absolute difference in the arms’ answer probabilities by
the chosen stop. A full proof still needs the joint law of all public
events and addressed replies, including the wake and decoder activity.
[Direct handoff proof](../proof/v3-oblivious-inference/isolated-application.md#direct-handoff-after-sender-exit)

The direct-slot proof also covers recipients that stop after a partial
read. Already delivered bytes form a prefix of the bounded Qwen text,
including when the decoder later fails. For this enrolled address the
private functionality can reconstruct each successful read from its length
and its evaluated answer. This preserves the environment’s adaptive
decisions and tests at every prefix. The remaining joint law includes
public metadata and the recipient's read times, lengths and statuses.
The recipient keeps its private observations. For two finite execution
laws, the test gap is at most the unpaired mass plus the paired mass
where the observer’s retained private state, reduced history or consumed
private bytes differ. The retained state can include the prompt and the
observer’s random choices. It stays private to the observer. A deployment
bound must use one causal simulator across the allowed inputs and strategies.
For the staged writer this bound includes adaptive host actions between
recipient probes and a stop before the first read. In four matched historical
pairs, including the public relay’s socket returns distinguishes all four
pairs by 20 ms, while their receipt and recipient observations still agree.
One concrete host test asks whether any socket return has been observed by
15 ms. It accepts one of the four genuine runs and none of the cover runs.
This retrospective gap of 1/4 identifies a public timing cost to investigate
with a threshold fixed before collecting new trials.
[Joint experiment](../proof/v3-oblivious-inference/staged_joint_view.rs) · [Stopped relay audit](../proof/v3-oblivious-inference/audit_stopped_reads.py)

For the staged writer, a per-step certificate is sufficient. If one fixed
receipt-time simulator matches at least `1 − ε` of the conditional mass
at each allowed step and preserves that relation for the next step, every
adaptive test through `d` steps has advantage at most `1 − (1 − ε)^d`.
The matched observations include host-only rounds and other private deliveries.
The deployment value of ε remains open. A complementary check compares the
same host test on two genuine protected inputs. Before any readiness
decision, matching the simulator seeds, public signals and stop suffices
for identical ideal host-test rates. In that case a genuine cross-input
rate gap of Δ requires any uniform whole-test advantage bound to be at least Δ/2.
[Cross-input lower bound](../proof/v3-oblivious-inference/causal_host_test.rs) · [Transition certificate](../proof/v3-oblivious-inference/staged_joint_kernel.rs)

The response-content proof starts from accepted Noise endpoints and the
ordinary client's admitted prompt. Under the channel primitive correctness
assumptions, matching handshake flights establish directional key agreement.
Delivery of the emitted response and completion of the client's receipt then
identify the candidate for registration. The
private reader proof checks event order at each publication gate, including
events with equal clock readings. The half-close archive illustrates why
endpoint evidence matters: the observer sent the full digest receipt on its
local socket, but zero receipt bytes were forwarded onward to the enclave.
[Key agreement](../proof/v3-oblivious-inference/peer_response_keys.rs) · [Stopped reader](../proof/v3-oblivious-inference/response_slot_handoff.rs) · [Relay prefix replay](../proof/v3-oblivious-inference/relay_response_prefix.py)

In the optional kernel-timed
receive profile, the enrolled receiver waits in the credentialed receive
itself. This removes the earlier readiness syscall from the completed
path. Teardown joins live workers before releasing their resources.
[Cross-arm bound](../proof/v3-oblivious-inference/checked_slot_coupling.rs) · [Read-prefix proof](../proof/v3-oblivious-inference/checked_slot_reads.rs) · [Private reconstruction](../proof/v3-oblivious-inference/checked_slot_reconstruction.rs) · [Kernel wait and native check](../proof/v3-oblivious-inference/isolated-application.md#one-blocking-receive-on-the-direct-slot-dispatcher)

For this direct-slot cover, the recipient can never observe a positive
queued-byte count or nonempty read before the qualified receipt, provided
the trace marks the receipt at its actual cut. The genuine probability
of such an observation lower-bounds the advantage against this cover.
Four matched historical fixture pairs gave zero hits on both arms at the
audited stops. The deployment probability remains open.
[Stopped-prefix proof](../proof/v3-oblivious-inference/checked_slot_reads.rs) · [Historical comparison](../proof/v3-oblivious-inference/audit_stopped_reads.py)

The opt-in receipt-gated writer closes this particular gap. Both arms
use the same wait for the qualified notification’s 2 ms publication delay
before emitting private bytes.
The positive-count or nonempty-read test before the visibility deadline
therefore has advantage zero on both modeled paths. Whole-history timing
and failure costs still require a deployment bound.
[Receipt-gated writer proof and replay](../proof/v3-oblivious-inference/isolated-application.md#gate-the-genuine-staged-writer-on-receipt)

For the shared writer, the proof also identifies the possible early EOF
or hangup. Before publication is permitted, it requires both a stage
failure or cancellation that closes the stage descriptor and release of
the guard descriptor. Before the guard’s retirement time that release
must itself be exceptional. The recipient can distinguish these outcomes
with a poll or a positive-capacity read even though both queue counts
are zero. Their deployment probabilities remain open.
[Writer closure and adaptive probes](../proof/v3-oblivious-inference/staged_receipt_gate.rs)

After the gate, the proof follows the adaptive recipient to the first
difference in its actual reply, retained metadata or stopping point.
Two unequal source bodies can still give identical stopped histories
when every consumed byte agrees. The bounded stage preserves the
decoder’s output prefix even on early source EOF or a short destination
write. The remaining probabilistic obligation is to certify how much
of the original trial laws agrees through those stops, including host
events and failures.
[Post-gate proof](../proof/v3-oblivious-inference/staged_receipt_gate.rs) · [Stage source and write effects](../proof/v3-oblivious-inference/staged_source.rs)

The gated receivers now share the credentialed sender-exit poll. For the
first readable return with mask 1 or 17, a causal simulator can restore
the exact-mask observation to a game that merges those two masks at a cost
of at most half the real probability of reaching that return. The opt-in single-read-set
wait returns the same singleton for both ordinary readable pidfd states.
For that enrollment, reconstructing returned membership from the ready
event and its descriptor costs zero at any adaptive stop. Exact return
timing, failures, other public observations and addressed replies still
require simulation. The unconditional deployment bound is 1.
[Single read-set application proof](../proof/v3-oblivious-inference/isolated-application.md#single-read-set-sender-exit) · [Full stopped-game reduction and kernel control](../proof/v3-oblivious-inference/isolated-application.md#credentialed-sender-exit-and-the-stopped-application)

The gated cover decoder now executes a sealed reference image. The strict
direct producer also hashes and loads one immutable checkpoint descriptor.
Successful verification transfers the isolated receipt-time application
proof to the selected model, subject to the digest collision and platform
premises. Failed starts and deployment timing still require a joint bound.
[Direct image binding and stopped Qwen theorem](../proof/v3-oblivious-inference/isolated-application.md#binding-the-direct-private-reference-to-its-checked-images)

**Privacy deficiency.** Receipt time is now permitted to reveal private
information, even for two prompts with the same readiness bit and public
schedule. Disjoint receipt times could let the host distinguish those
prompts perfectly while the weakened simulation claim still holds.
The original V3 target, which charges this timing leakage, remains a
separate stronger claim. Exact send, enqueue, payload publication and
closure times, failures, contention, and the host's intervening
observations still require simulation given the authorized online
leakage. The unconditional deployment upper bound is 1 for both targets.
[Receipt-time profile and obligations](../proof/v3-oblivious-inference/isolated-application.md#notification-receipt-time-profile)

For example, suppose two admitted prompts both yield readiness 1 under
the same host strategy. In a hypothetical execution the first prompt
always gives a receipt 1 ms after the public dispatch target and the
second always gives one 2 ms after it. A host that tests whether the
receipt came within 1.5 ms distinguishes the prompts with probability
gap 1. A simulator given the genuine timestamp at receipt reproduces
that test exactly. This example describes the permitted worst case.
It makes no claim about measured Qwen timing. For the active proof,
the remaining task is to match what the host saw before receipt and
what it sees afterward, including correlations with the disclosed time.

**Completed conditional application proof.** With an isolated public I/O
machine, protected bounded evaluation and an ideal authenticated channel,
one causal simulator reproduces the whole stopped history, including exact
public clock readings and addressed private results. Its distinguishing
advantage is **0** in that profile. The full assumptions and the Verus
theorem are in the [isolated application proof](../proof/v3-oblivious-inference/isolated-application.md).

The first relaxation permits incremental private reads after authentication.
The recipient can act on any prefix, stop, or close before reading the rest.
The isolated-profile bound is still **0** with the same public simulator.
[Incremental delivery proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-1-incremental-private-delivery)

The second relaxation exposes each host read's requested and returned byte
counts for the fixed 16-byte response body. With a public offer and a
public-path service allowance, the simulator can reproduce every partial
count while the recipient reads its private decoded answer independently.
The conditional application bound remains **0**.
[Public transfer-count proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-2-public-transfer-counts-for-the-padded-response)

The third relaxation lets private work affect the read allowance and next
transport state. If the conditional probability of a discrepancy fits a
cumulative budget ε on every matched path, including retries, the full
adaptive application advantage is at most **ε**. The public simulator still
uses the 16-byte counter. [Read discrepancy budget](../proof/v3-oblivious-inference/isolated-application.md#relaxation-3-a-bounded-private-influence-on-public-reads)

The fourth relaxation includes the exact host-visible return tick for each
public read in that same budget. A discrepancy in the tick, effective count
or successor transport state is charged once. The conditional application
bound remains **ε**, including for hosts that stop based on the observed tick.
[Exact read-return timing](../proof/v3-oblivious-inference/isolated-application.md#relaxation-4-exact-read-return-timing)

The fifth relaxation bounds advantage by the probability of the first unequal
observed round. It permits distinct hidden states and tapes and removes the
per-path fee requirement. The complete stopped view includes exact public
timing and addressed private replies. [First observed difference](../proof/v3-oblivious-inference/isolated-application.md#relaxation-5-charge-the-first-difference-in-the-observed-history)

The sixth relaxation proves the bounded Qwen evaluator used by the simulator
from the fixed-round service and ordinary reference generation contracts.
Both application bounds now cover recipient reads of the decoded result,
including failure and successful empty text. [Bounded Qwen evaluator](../proof/v3-oblivious-inference/isolated-application.md#relaxation-6-derive-the-private-evaluator-from-bounded-qwen-generation)

The seventh relaxation derives decoder readiness and exact BF16 weights from
the supplied checkpoint and workspace sizes. On the authenticated-loader
path a returned record inconsistent with the selected checkpoint yields two
different byte strings with the configured digest. [Checkpoint and workspace proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-7-derive-decoder-readiness-from-the-checkpoint-and-workspace)

The eighth relaxation binds the Linux mailbox worker to a sealed copy of
the checkpoint hashed by its supervisor. Path stability between verification
and worker startup is no longer a premise for the genuine shadow and cover
launches. [Sealed checkpoint handoff](../proof/v3-oblivious-inference/isolated-application.md#relaxation-8-bind-the-linux-mailbox-worker-to-the-verified-checkpoint)

The ninth relaxation includes failed starts and unequal readiness laws in the
full application bound. Only overlapping mass on identical observed startup
histories incurs the conditional cost of later work. [Startup probabilities and continuation](../proof/v3-oblivious-inference/isolated-application.md#relaxation-9-include-unequal-startup-and-failed-reservations)

The tenth relaxation also binds the worker executable to the bytes checked
at startup. Both supervisor roles execute the sealed descriptor with a
common native argument list. [Worker executable handoff](../proof/v3-oblivious-inference/isolated-application.md#relaxation-10-bind-the-worker-executable-at-launch)

The native worker also starts with an empty environment in both roles.
The bootstrap receives only the optional public CPU assignment.
[Worker startup environment](../proof/v3-oblivious-inference/isolated-application.md#relaxation-11-fix-the-native-worker-environment-at-exec)

Both roles execute descriptor 5. A verified descriptor handoff preserves
the enrolled images and the native check confirms a common kernel-recorded
executable name. [Worker executable name](../proof/v3-oblivious-inference/isolated-application.md#relaxation-12-fix-the-kernel-recorded-worker-executable-name)

Both worker output streams now use a verified Linux null device. The
worker cannot write diagnostics to the supervisor readiness pipe or keep
its writer alive through these descriptors. [Worker output channels](../proof/v3-oblivious-inference/isolated-application.md#relaxation-13-remove-the-workers-inherited-output-channels)

A queued readiness packet now requires a negative worker-exit sample in
both roles. The startup theorem allows distinct rejection causes to share
a terminal history when all observations match. [Reservation readiness](../proof/v3-oblivious-inference/isolated-application.md#relaxation-14-validate-reservation-readiness-against-worker-exit)

The startup bound also accepts an aggregate comparison of the original
startup laws and an average continuation guarantee on a chosen group of
exact histories. [Aggregate startup certificate](../proof/v3-oblivious-inference/isolated-application.md#relaxation-15-certify-startup-overlap-across-a-group-of-exact-histories)

A partial coupling can also certify matched startup mass directly and
charge later risk only on matched outcomes. [Startup coupling](../proof/v3-oblivious-inference/isolated-application.md#relaxation-16-use-a-partial-coupling-of-startup-executions)

The bounded Qwen proof also accepts separate real and ideal startup state
spaces. Multiple hidden states can match one opposite state when the full
observations agree and the pairwise continuations preserve their original
conditional rates. [Hidden startup states](../proof/v3-oblivious-inference/isolated-application.md#relaxation-17-pair-distinct-hidden-startup-states)

The continuation rates may also vary across pairs sharing a startup state.
The proof checks their total passing and failing mass against the two
original experiments. [Mixture of continuations](../proof/v3-oblivious-inference/isolated-application.md#relaxation-18-preserve-continuation-probabilities-across-a-mixture)

A normalized table of complete stopped histories now supplies the
continuation budgets for every final test under a fixed adaptive strategy.
[Complete history certificate](../proof/v3-oblivious-inference/isolated-application.md#relaxation-19-check-complete-histories-once-for-all-final-tests)

The mixture bound now requires valid branch probabilities only along
reachable continuations on each side. These probabilities also establish
normalization of the complete-history tables. [Reachable branches](../proof/v3-oblivious-inference/isolated-application.md#relaxation-20-derive-table-normalization-from-reachable-branches)

For a fixed adaptive strategy with known finite original laws, the proof
now computes the exact worst-case final-test advantage directly from the
two distributions of complete observations. [Exact stopped-history advantage](../proof/v3-oblivious-inference/isolated-application.md#relaxation-21-compute-the-exact-final-test-advantage-from-both-laws)

If only simultaneous probability intervals are available, the Qwen
theorem accepts the sharp worst-case bound consistent with normalization
and those intervals. [Interval certificate and calculator](../proof/v3-oblivious-inference/isolated-application.md#relaxation-22-bound-advantage-from-intervals-on-history-probabilities)

An interval certificate may now cover only selected complete histories.
The bound allows the two experiments to have entirely disjoint unlisted
outcomes. [Partial history support](../proof/v3-oblivious-inference/isolated-application.md#relaxation-23-allow-unlisted-complete-histories)

A fixed-size audit of paired complete observations can also give a confidence
upper limit for one bounded input and interactive strategy. This requires a
justified conditional sampling law and faithful observations through stop.
[Paired audit theorem and collection format](../proof/v3-oblivious-inference/isolated-application.md#relaxation-24-bound-advantage-from-paired-complete-histories)

The audit may also use approximate execution laws. A certified upper bound
on their combined conditional probability error adds once to the paired
confidence limit. [Approximate audit theorem](../proof/v3-oblivious-inference/isolated-application.md#relaxation-25-allow-bounded-error-in-the-audit-laws)

A local certificate over every allowed request and host action now covers
all adaptive strategies and final tests at once. A relation preserving equal
complete observations with at least 1 − ε conditional mass per round gives
advantage at most 1 − (1 − ε)ᵈ over d rounds. [Uniform Qwen theorem](../proof/v3-oblivious-inference/isolated-application.md#relaxation-26-cover-all-adaptive-strategies-with-a-local-certificate)

The uniform certificate needs normalized probability laws only along
positive-probability branches before the horizon. Zero-mass pairings
contribute no continuation obligations. [Reachable original laws](../proof/v3-oblivious-inference/isolated-application.md#relaxation-27-check-probability-laws-only-on-reachable-branches)

The product bound can count opportunities for a discrepancy instead of all
host rounds. The checked single-slot channel incurs its sample-erasure
probability once over any finite number of probes. Applying that count to
the whole application also requires matching the surrounding observations.
[Counted opportunities](../proof/v3-oblivious-inference/isolated-application.md#relaxation-28-charge-only-opportunities-for-a-discrepancy)

A persistent parameter such as a session clock phase can be charged once
through the overlap of its two original laws. Conditional continuations
must still account for the complete timed observations at each shared phase.
[Session certificate and timing example](../proof/v3-oblivious-inference/isolated-application.md#relaxation-29-account-for-a-persistent-session-parameter-once)

For a fixed strategy the calculator can use a joint law of first timestamps,
elapsed times and all remaining observations. Consecutive ticks with the
same per-history masses share one calculation, and conservatively specified
partial laws also give a bound. [Exact timing histories](../proof/v3-oblivious-inference/isolated-application.md#relaxation-30-use-the-joint-law-of-exact-timestamps-and-observations)

A timing band may now have arbitrary internal probabilities. A lower bound
on its total mass and an upper bound per complete history suffice to
calculate forced overlap. In the padded-notification profile a visible
requested target can supply the individual cap under the uniform-draw premise.
[Aggregate timing evidence](../proof/v3-oblivious-inference/isolated-application.md#relaxation-31-use-total-probability-and-a-cap-within-each-timing-band)

Separate fixed-size real and ideal campaigns can estimate the total
probabilities of a predeclared group of complete histories. Their tickets
need no pairing. The confidence upper limit accounts for sampling error
and any certified per-arm hit inflation. [Unpaired group audit](../proof/v3-oblivious-inference/isolated-application.md#relaxation-32-calibrate-group-probabilities-from-separate-arm-runs)

Either arm of the group audit can use a confidence limit valid at every
inspection and stop based on its results. The sampling premise applies to
each attempted run and still includes inconclusive captures. [Sequential group audit](../proof/v3-oblivious-inference/isolated-application.md#relaxation-33-inspect-separate-arm-audits-through-stopping)

Separate arm samples also give a bound without per-history caps when both
arms revisit predeclared exact histories. Each such history contributes the
smaller of its two simultaneous mass floors. [Exact-history audit](../proof/v3-oblivious-inference/isolated-application.md#relaxation-34-measure-overlap-at-exact-histories)

Exact histories may also be discovered online. Each history's first
appearance starts a new test using only later attempts, with an error
budget assigned by discovery order. [Online history discovery](../proof/v3-oblivious-inference/isolated-application.md#relaxation-35-discover-exact-histories-during-collection)

An inconclusive capture can depend arbitrarily on the outcome. Recording it
as a miss preserves both sampling laws when all attempts are counted and
retained hits are faithful. [Collector erasures](../proof/v3-oblivious-inference/isolated-application.md#relaxation-36-allow-outcome-dependent-capture-loss)

For predeclared targets, even missing attempt records can be covered by an
upper bound on launches and distinct witnesses for the retained hits.
A campaign with a fixed slot budget can stop early and count every unused
slot as a miss. [Sparse audit proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-37-bound-attempts-when-records-disappear)

The trusted campaign launcher enforces each fixed budget by committing a
slot before starting the capture. Concurrent starts and failed captures
consume distinct slots, and scoring uses the original stored plan.
[Launch-budget enforcement](../proof/v3-oblivious-inference/isolated-application.md#relaxation-38-enforce-the-fixed-launch-budget)

A group audit can also credit an attempt whose exact timestamp is unknown
when every compatible complete history belongs to its predeclared group.
The host retains its exact clock in the application theorem.
[Partial observation proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-39-certify-group-membership-from-partial-observations)

The group audit can replace per-history caps with a lower bound on the
overlap of the exact conditional history laws inside the group. Even
perfect agreement on a two-tick window alone permits any exact advantage
from zero through one. [Conditional overlap and two-tick proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-40-use-conditional-overlap-inside-a-timing-window)

An audit may instead check the complete history nominated by the actual
timing ticket on each attempt. The map and the probability of following it
may vary with the ticket. Unconditional ticket budgets and separate-arm
hit counts then bound the overlap. [Realized-ticket proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-41-audit-agreement-with-the-realized-timing-ticket)

Uniform draws are optional when the two source laws can be compared
directly. On tickets with the same complete-history nomination, a
one-sided bound on the difference in ticket probabilities suffices.
[Relative ticket proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-42-compare-the-ticket-sources-directly)

The audit may also estimate the probabilities of predicted complete
histories directly from ticket samples. The source laws can differ
arbitrarily. Each arm then pays once for its mass of incorrect predictions.
[Prediction audit](../proof/v3-oblivious-inference/isolated-application.md#relaxation-43-audit-the-distribution-of-predicted-histories)

Either arm can use certified complete observations directly, dispensing with
its ticket and prediction-error estimate. The theorem also bounds overlap
by correcting the two predicted mass floors separately for each history.
[Mixed observation proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-44-use-direct-observations-on-either-arm)

A prefix-only witness through a fixed public cut can earn credit when
the conditional overlap of the remaining complete execution is certified
for that same prefix. An authenticated complete history ending before
the cut needs no continuation estimate.
[Prefix and continuation proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-45-audit-a-prefix-and-certify-its-continuation)

The pinned fixed-input and early-cutoff clients share the native challenge
fill and framing path. At an ordered stream cut the observed byte count
and the exposed portion of the fill suffice to reconstruct the challenge
bytes exactly. Timing, failure and subsequent observations remain in the
joint history.
[Stopped challenge proof](../proof/v3-oblivious-inference/isolated-application.md#relaxation-46-derive-the-initial-challenge-bytes-at-a-stopped-write)

For a host observing attempted writes, the first body entry exposes the full
challenge even on a failed send. The draw and the sequence of entries and
returns determine every retry buffer. Local fault controls exercised both
pinned clients in each role.
[Attempted challenge writes](../proof/v3-oblivious-inference/isolated-application.md#relaxation-47-derive-every-attempted-challenge-write)

The offer receive sizes in both pinned clients are determined by the
four-byte header, prior return counts and failure outcomes. A joint
history certificate can reconstruct the requested lengths at every
framing cut while retaining the observed certificate bytes and times.
[Stopped offer reads](../proof/v3-oblivious-inference/isolated-application.md#relaxation-48-derive-the-clients-offer-read-sizes)

After a complete offer read, the client's initial format branches, limit
check and first configuration-digest mismatch are determined by public
offer fields. Both pinned ELF paths were checked.
[Initial offer validation](../proof/v3-oblivious-inference/isolated-application.md#relaxation-49-derive-the-initial-offer-validation-branches)

For an approved handshake the authenticated report binding is determined
by the public challenge, key and deployment fields. The Nitro adapter
connects the wire calculation to the signed report data; all 16 archived
fixed-input and early-cutoff offers passed independent recomputation.
[Authenticated wire binding](../proof/v3-oblivious-inference/isolated-application.md#relaxation-50-reconstruct-the-authenticated-report-binding-from-the-wire)

The authentication witness for a signed document can be reused over
its freshness and certificate-validity window. The pinned verifier accepted
all 304 whole-second readings in each of 16 archived windows. Visible
timing remains part of the application history.
[Verification clock windows](../proof/v3-oblivious-inference/isolated-application.md#relaxation-51-allow-different-verification-clock-readings)

**Current deployed application bound.** For the 64-byte, two-token profile, the
unconditional distinguishing-advantage upper bound is **1**. The ordered
tokenizer proves the Qwen request contents and a fixed packing-kernel order.
For the global reducer, the native audit fixes the retired instructions and
data addresses at matched progress. An online reduction preserves the full
adaptive experiment when those machine rows are represented by observable
progress counts. The missing deployment quantity is the joint law of those
counts with host-visible timing, scheduling, partial I/O, failures and
addressed delivery. A process instruction total or a collection of signed
successful sessions supplies no uniform lower bound on that law's overlap.
[Ordered tokenizer](../proof/v3-oblivious-inference/README.md#one-packing-cycle-per-physical-byte) ·
[Adaptive stopped-view reduction](../proof/v3-oblivious-inference/record_stopped_game.rs)

The single-cursor client submits the 36-byte receipt in one framed write.
A positive prefix implies successful response opening. A returned worker
with a short local receipt misses its first release cutoff. A peer that
has already read all 36 bytes can still be ahead of the local send return.
The simulator uses the existing checkpoint bit for this distinction.
[Receipt and cutoff](../proof/v3-oblivious-inference/README.md#one-receipt-write-cursor)

The atomic-release profile couples publication and consumption through a
single byte. Its sole exchange returns either the published readiness bit
or an empty result and permanently closes the slot. For an observer of
whether that exchange returned a value, the simulator can cover the
remaining publication order with one fair coin if its legal base identifies
the first probe. If the probe stays hidden and there are at most B game
rows, B + 1 tickets suffice instead. Both bounds retain actual timestamps,
failures, private replies and other observable effects in the residual.
[Atomic slot and stopped-game bounds](../proof/v3-oblivious-inference/README.md#simulating-the-atomic-probe-at-adaptive-stops)

For an observer reading the dispatcher's addressed datagram, the byte can
be reconstructed from the existing cutoff bit at every adaptive stop. If
the remaining joint observations and private replies match with probability
β, including whether and when an attributed read returns, the advantage
for this view is at most **1 − β**. A host that also observes the exchange
or sender entry retains those events in its view. After one attributed
receive, every subsequent modeled FIFO action preserves the fact that
the epoch has no remaining dispatcher datagram. If both arms sample the
return clock under the same conditional law given the dequeue state, that
sampling adds zero to the distinguishing bound. The deployment still needs
a uniform bound on the state at dequeue and on the other observations.
[Attributed receiver and timing](../proof/v3-oblivious-inference/README.md#attributed-notification-receipt)

For a trusted receiver exposing only one checkpoint, suppose the probability
of reporting the latched bit lies in a public interval `[lo, hi]` at a matched
history. Reporting the bit with the midpoint probability costs at most half
the interval width when the full timed continuation laws match. If those
laws differ, the proof also charges the conditional errors after presence
and absence. The deployed socket exposes earlier host observations.
[Checkpoint receiver bound](../proof/v3-oblivious-inference/README.md#one-receive-opportunity-with-a-hidden-queue)

For finite laws with exact timing, each joint dequeue history and stopped
continuation contributes the smaller of its genuine and simulated
probability masses to the overlap. The application bound is one minus the
sum of these contributions when the table covers both whole application
laws. This retains queue probes and packet timestamps. Restricting a
userspace reader to one call leaves those observations available to the
host. [Exact timing at dequeue](../proof/v3-oblivious-inference/README.md#exact-timing-at-the-public-dequeue)

For finite stopped execution laws, an alternative certificate bounds each
next outcome's conditional probability ratio in both directions. If R bounds
the product of those factors on certified paths, and the remaining paths have
genuine and simulated masses u and v, full-view advantage is at most
`(R − 1 + u + v)/(R + 1)`. The proof allows adaptive stops, exact clock
times and correlated steps. The available captures have yet to establish
deployment values of R, u and v uniformly for one legal simulator.
[Likelihood-ratio proof](../proof/v3-oblivious-inference/README.md#a-likelihood-ratio-bound-for-the-stopped-application)

The pinned receiver kernel emits a 12-byte credential record with a PID,
unsigned UID and unsigned GID. At a matched observation the bytes covered
by already public, receiver-mapped IDs contribute a likelihood factor of
one. If only the attributed PID is known, this covers at most four bytes.
For the successful native receive path with the same enabled records and
public control-buffer capacity, Verus also determines header presence,
copied lengths and control truncation. The exact return time, fault paths
and whether this receive occurs still need a joint law. [Credential prefix proof and live controls](../proof/v3-oblivious-inference/README.md#sender-credentials-at-an-exact-receive-cut)

The two reader-owned epochs now link each authenticated offer's module ID to
its own non-debug launch and all three PCRs to the inspected V3 EIF. The
packaged guest boot components match the earlier x86 PID 1 audit, which
bounds launches to one per execution of init under its stated premises.
The host-side receiver and joint timing law remain separate obligations.
[Image and launch binding](../proof/v3-oblivious-inference/README.md#which-service-ran-in-the-two-reader-owned-epochs)

The enrolled reader now creates and binds its own notification socket.
The launcher consumes its report through a pipe. The host still observes
that report's timestamp. At a stop where a report is available with the
same probability p in both executions, any conditional timestamp test with
acceptance gap d gives full-view advantage at least p·d. The socket change
removes the launcher's duplicate descriptor. It supplies no deployment
bound on p or d. [Socket ownership and stopped-report proof](../proof/v3-oblivious-inference/README.md#the-reader-owns-the-notification-socket)

The reader now publishes a successful report with one 57-byte write.
The report preserves the raw timestamp precision and sender credentials.
With the six-byte startup greeting as the only earlier write to an
ordinary fresh pipe, the proof rules out a capacity stall from that
greeting after any sequence of drains. In two fresh non-debug Qwen epochs,
both readers made the 57-byte write and both clients delivered `Прив`.
All 60 CPUs eligible for private work shared the notification CPU's
last-level cache and NUMA node. A per-CPU capability check found no alternative
local placement across all 62 online CPUs and no guest-visible Intel resource
allocation facility. The capture can now require distinct CPU cache and NUMA
domains on machines that offer them. [Host isolation evidence](../proof/v3-oblivious-inference/README.md#notification-placement-and-resource-control-on-the-capture-host)

Exact publication time, external
interference and failures still count in the application game.
[Fixed-size report proof](../proof/v3-oblivious-inference/README.md#fixed-size-receiver-report-on-the-launcher-pipe)

The current capture reader waits in a blocking kernel receive with a
socket timeout. Local traces for both readiness bytes remove the earlier
Python timeout's separate readiness poll from the ordinary successful
path. Host polling, packet stamps, scheduling, errors and exact return
times remain observable. [Blocking receiver](../proof/v3-oblivious-inference/README.md#one-blocking-receive-on-the-notification-socket)

A non-peeking receive can remove the epoch notification before copying it
to the caller. The native queue audit and stopped-view theorem account for a
failed or pending read after removal. Subsequent modeled FIFO actions cannot
recover the same packet. Exact removal time and partially visible results
still require a joint bound. [Dequeue before completion](../proof/v3-oblivious-inference/README.md#dequeue-can-precede-an-unsuccessful-receive)

A host may peek repeatedly at the same notification. For a publicly
identifiable packet with a stable positive stored timestamp, the first
complete timestamp and subsequent presence markers reconstruct all its
qualified stamp values. Each peek's timing, outcome and other fields
remain in the joint law. [Repeated packet timestamps](../proof/v3-oblivious-inference/README.md#repeated-timestamps-on-one-addressed-packet)

On the pinned x86-64 path a truncated timestamp control message can already
reveal the exact packet time. Twelve timestamp data bytes determine the
original positive kernel nanosecond count. Earlier public clock bounds can
also resolve shorter prefixes. The first such observation and its exact
timing still require a joint law. [Partial timestamp disclosure](../proof/v3-oblivious-inference/README.md#a-truncated-control-message-can-disclose-the-exact-packet-time)

The paired stack-latch capture fixes its absolute deadline from the public
receiver-ready handshake before loading the private prompt or setting up
either worker. Setup time can affect whether the work finishes by cutoff.
The nominal release opportunity is fixed at a matched handshake sample.
[Receiver-ready schedule](../proof/v3-oblivious-inference/README.md#receiver-ready-origin-for-the-public-cutoff)

Under the pinned clients' absolute-wait and monotonic-clock contracts, a
public lower bound on authentication at least 209 seconds after the
receiver-ready origin rules out release-thread startup in both roles.
This resolves the dispatcher send on those histories. Other observable
activity remains in scope. [Late authentication and the entry cutoff](../proof/v3-oblivious-inference/README.md#publicly-late-authentication-rules-out-dispatcher-entry)

The same entry gate constrains the first application-request byte. The
relay sees an empty request prefix during the first second after the
receiver-ready origin. If the host keeps authentication pending through
second 209, that prefix stays empty even at later stops. This covers
partial headers and leaves the timing of the handshake, EOF, and other
host observations in scope. [Stopped request prefixes](../proof/v3-oblivious-inference/README.md#when-a-stopped-relay-must-have-an-empty-application-request-prefix)

The receiver-clock launchers now give both clients a Unix stream socket
on stdin and a pipe on stdout. On the earlier launchers the file type of
either descriptor distinguished the two roles on a successful observation.
The updated proof reconstructs each such type from the descriptor queried.
Whether and when the observation succeeds, socket shutdown, queue contents
and actual I/O still need a joint bound wherever visible.
[Client descriptor types](../proof/v3-oblivious-inference/README.md#client-descriptor-types-at-an-adaptive-stop)

The fixed-input client removes the genuine owner's write shutdown and
preloads the same number of stdin bytes in both roles. The simulator
can supply the public cover record without knowing the user's length.
Successful preloading leaves 65 unread bytes until the first client
read. For every bounded byte string the genuine reader reconstructs
the entire previous tokenizer input template. The setup times, later
read progress, cover control messages and other observations still
require a joint law. [Fixed local input record](../proof/v3-oblivious-inference/README.md#a-fixed-input-record-on-the-open-client-socket)

A relay can decide whether a complete request was forwarded by a public
stop before readiness is disclosed. For two inputs whose genuine forwarding
rates differ by g, any simulator whose corresponding rates differ by at
most δ incurs worst-case advantage at least max(0, g − δ)/2. Replaying
the six fixed-input sessions gives the decision before cutoff in each
case. A malformed rejection and a valid acceptance do not establish a
rate gap between two valid bounded prompts. [Pre-disclosure request test](../proof/v3-oblivious-inference/README.md#request-forwarding-before-the-readiness-disclosure)

On the fixed-input binary, a successful monotonic clock sample strictly
before the deadline guards both request-worker starts. If a public event
puts authentication at or after second 209 of the 210-second profile,
the application-request prefix stays empty in both arms. The rule covers
valid inputs and partial headers. The relay can still observe the timing
of handshake and closure. [Late entry on the fixed-input binary](../proof/v3-oblivious-inference/README.md#late-entry-on-the-fixed-input-binary)

The early-cutoff profile now tests the absolute wait target before role
selection. A target at or after the epoch cutoff takes a common wait and
error path. Neither client reads its local prompt record, and the cover
owner never starts its private encoder. In four signed short-cutoff
controls both valid prompts took this path in both roles. Two normal
210-second epochs retained private delivery and the shared one-byte
notification. The measured return delays after the public opportunity
were 168,678 ns (genuine) and 237,688 ns (cover). A simulator
can derive the branch from an already public time interval that lies
wholly on one side of the threshold. Ambiguous intervals, local resets,
exact return times and earlier setup still require comparison.
[Early cutoff before private preparation](../proof/v3-oblivious-inference/README.md#skip-private-preparation-on-a-publicly-impossible-release)

The public-notification client gives the two roles one linked release
thread, timer wait and send callback. At a matched latched bit, with the
same public queue effects and timed host observations, its stopped path
matches without disclosing private work state. The host keeps its raw
socket observations. Private effects on scheduling and shared resources
still need to be bounded, as do late publication and actual dispatch.
[Public notification implementation and proof](../proof/v3-oblivious-inference/README.md#one-public-notification-thread-in-both-roles)

The placed notification profile puts the shared sender and receiver on one
logical CPU and excludes the entire physical core from the enrolled private
workload. Under preserved masks, direct competition from those private
tasks contributes zero to the stopped-path bound. The more general bound
charges a reached competing runnable task only if it changes the public
transition. Shared-cache, memory and other timing effects still require
a bound for the original deployment laws.
[CPU placement and application bound](../proof/v3-oblivious-inference/README.md#cpu-placement-of-the-shared-sender-and-receiver)

A cache inventory places the notification core's L1 instruction, L1 data
and L2 caches entirely on CPUs 0 and 32. Under preserved masks and local
allocation, the prefix proof removes direct private allocations from all
three caches. The same inventory places every eligible private CPU in the
sender's L3 domain. Coherence effects, including transfer of the readiness
latch, can persist across cores and still enter the timing bound.
[Host cache inventory and prefix proof](../proof/v3-oblivious-inference/README.md#which-notification-caches-admit-direct-private-allocations)

The isolated-latch client gives the readiness byte a dedicated 64-byte
aligned allocation. On the observed 64-byte coherence lines, stores into
disjoint physical allocations contribute zero direct updates to the latch
line while the allocation is live. The coordinator's publication and the
sender's exchange still touch the same byte. Their ownership transfer,
the new allocation's timing and failure, L3 and queue effects remain in
the joint timing comparison.
[Isolated allocation and proof](../proof/v3-oblivious-inference/README.md#keeping-other-writable-objects-off-the-readiness-cache-line)

The stack-latch client reserves the line in the common caller before
selecting the trusted role. This removes the dedicated latch allocation
and its failure path. In the pinned executable the virtual latch address
is determined by the common frame. If the host has already observed
the session-buffer address, all later latch addresses can be reconstructed
exactly. Otherwise the first visible latch address is retained. This is a
lossless reduction at adaptive stops and retains all timing observations.
For a coupling with the original marginals, the full-view advantage is
bounded by the probability that the remaining stopped observations differ
or that the first unresolved latch address differs. The remaining view
keeps each access time, stack mapping observations, cache-line transfer
effects, kernel I/O and addressed results. The deployment has yet to
establish a numerical upper bound below 1 on this joint event.
[Common stack line and stopped-view proof](../proof/v3-oblivious-inference/README.md#one-readiness-line-before-the-trusted-role-choice)

Two existing frame accesses bracket the readiness line. With 64-byte lines
and 4 KiB base pages, either identifiable reference determines the latch's
line offset within its page. When the host sees both physical addresses,
one reference always lies on the latch page. For full physical line
addresses the remaining correction is the net change in that page's
physical frame number since the selected access. Unobserved references
are unavailable to the simulator, and exact timing remains in scope.
[Physical-line reconstruction](../proof/v3-oblivious-inference/README.md#physical-addresses-of-the-stack-latch)

The addressed AF_UNIX receiver can also obtain the kernel's packet
timestamp when it reads the byte. The enrolled host kernel stamps the
packet before queue insertion. A verified conversion bounds the stamp
relative to the monotonic gate given a bound on the change in clock offset.
A simulator for this observation must account for both the delivered stamp
and the read return. It can match the total delay while the intermediate
enqueue and dequeue times differ if those times stay hidden. Host-visible
intermediate events remain part of the application view.
[Kernel replay and clock proof](../proof/v3-oblivious-inference/README.md#locating-the-kernel-packet-stamp)

The timing gap persists even with a fixed public wake, a timely positive
bit and one successful notification. If N send-entry ticks remain feasible
and the simulator has to generate the timestamp from one fixed law, some
permitted point law gives an exact-time test advantage at least 1 − 1/N.
Here the real timing law is chosen after the simulator law. Applying this
result to a particular deployment requires specifying which timestamps the
host sees and which scheduling outcomes the simulator can obtain online.
[Quantifiers and proof](../proof/v3-oblivious-inference/README.md#what-an-unspecified-dispatch-delay-costs)

There is also a fixed timing law in the receiver model that preserves every
recorded schedule on the measured prompts. Suppose N other prompts reach
a common release history, and the platform assumptions permit their enqueue
times to fall on N distinct observable ticks. Assign a tick to each prompt
once, before choosing a simulator. An environment that privately selects
a uniform prompt can check whether the returned time matches its choice.
The real test accepts with probability 1. With the same legal information
for all choices the ideal test accepts with probability at most 1/N.
Even if one readiness bit varies with the choice, its two possible values
raise the ceiling only to 2/N when all other simulator information is
independent of that choice. A deployment proof can exclude this law by
bounding the dependence of dispatch or dequeue time on the private input.
[Fixed timing law and input check](../proof/v3-oblivious-inference/README.md#one-timing-law-for-unmeasured-prompts)

For one ordinary client record reduction, let `B` bound the number of
observations whose progress the simulator must predict. Let `β` lower-bound
the probability that a legal base simulator matches every remaining host and
recipient observation through the actual stop under a coupling of the original
execution laws. The conditional advantage bound is
`1 − β / binom(12,306,838,201 + B, B)`. Publicly known entry/completion
phases cost no guesses. Neither a positive deployment value of β nor a tight
deployment value of B has been certified.
[Online progress proof](../proof/v3-oblivious-inference/README.md#online-progress-at-adaptive-stops)

The two ordered binaries also have at most 27,326 possible architectural
instruction totals for an ordinary completed packing invocation, including
its callees. A simulator can guess that total once and reuse it at each
publicly identifiable post-completion observation. For this counter alone
the matching probability with an ideal uniform draw is at least 1/27,326.
Private-dependent branches within packing and the time of completion remain
observable where the experiment admits them.
[Completed packing and caller paths](../proof/v3-oblivious-inference/README.md#native-packing-totals-and-caller-paths)

A further simulator guesses the bounded prompt once per epoch. This
avoids a fresh guessing cost at each observation of deterministic
preparation driven by the same public inputs. For valid UTF-8 its uniform
match probability is about 6.445 × 10^-139. For exact raw bytes, including
malformed inputs, it is about 7.429 × 10^-155. Both factors multiply the
residual joint overlap. The complete application still lacks a positive
deployment value for that overlap.
[Prompt domains and adaptive replay](../proof/v3-oblivious-inference/README.md#guessing-the-bounded-prompt-once-per-epoch)

In the canonical-input profile the full 136-byte preparation allocation
and selected length agree after *any* two completed bounded malformed reads.
The two pinned validation and masking kernels also have a fixed architectural
schedule at matched progress. One rejection representative therefore covers
the canonical arguments of the continuation. Input I/O, progress at timed
observations and other deployment effects still need a joint bound. The pinned genuine and cover clients also enter distinct
role-specific code after authentication. If the host sees the trusted
client's role dispatch target, the conditional distributions of that
observation are disjoint on runs that reach it. This limits the current
cover candidate under that stronger observation boundary.
[Canonical preparation](../proof/v3-oblivious-inference/README.md#canonical-backing-storage-after-bounded-validation)

The public-dispatcher profile freezes eligibility at the receipt cutoff. A
separate client thread has one publication opportunity 100 ms later and can
send one byte without waiting for the private worker or for queue capacity.
A missed opportunity ends the epoch's publication. Under a common public
driver, Verus proves that the modeled views can differ exactly on a cutoff
disclosure mismatch or an observable difference in latch availability.
For different drivers the refined proof charges actual wake and syscall
differences, including timestamps, and any difference in the remaining
host or recipient view. A hypothetical send that neither arm issued adds
zero. The probabilities of these events still require bounds. The
unconditional application advantage upper bound remains 1.
[Proof and native evidence](../proof/v3-oblivious-inference/README.md#one-public-dispatch-opportunity)

The dispatcher cover reader also waits for the enrolled cover client to
exit successfully before passing a private record to its recipient. A
positive public byte alone cannot authorize the handoff while the
dispatcher's send is pending. For two genuine records on the same
bounded request, any two completed addressed text deliveries agree.
After accounting for the stopped dispatch and host view, only a
difference in whether that text delivery occurred adds to this bound.
[Joined delivery rule and proof](../proof/v3-oblivious-inference/README.md#private-delivery-after-dispatcher-completion)

The private reader now has an exact ordinary-return contract for every
16-byte response. The wire parser and tokenizer must both accept for
addressed text to exist. A one-token EOS response produces a successful
empty answer. A padded failure or a first ID outside the tokenizer table
produces no text. The private reference preserves this distinction in
its evidence. [Private text proof and native checks](../proof/v3-oblivious-inference/README.md#when-a-fixed-record-produces-private-text)

The stopped-view proof also covers ordered partial reads from a private
answer stream. Once the dispatcher, addressed completion and remaining
observations match, the returned byte chunks agree exactly when the
cumulative byte positions agree at every read. The source-level writer
proof includes short writes and flush failures. Actual read counts,
timing and status still need a deployment law.
[Private stream proof](../proof/v3-oblivious-inference/README.md#ordered-private-reads-after-dispatcher-release)

The protected cover decoder now starts with an empty pipe before the
cutoff. Its first text read still depends on the addressed record
handoff. The proof gives a sharp lower bound on the interval of
payload disagreement caused by this ordering for fixed read times.
[Handoff bound and measurements](../proof/v3-oblivious-inference/README.md#starting-the-protected-reader-before-the-cutoff)

For every successfully encoded bounded input, the client constructs a
valid wire request. The proof checks the enrolled tokenizer tables and
follows normalization, token merging, the encoded count and the unused
slots through the service admission predicate. The private Qwen
reference produces a genuine 16-byte record on every ordinary decoder
return, including numerical failure and cancellation. This uses the same
weights, native decoder contract and two-token capacity. The proof binds
the private input bytes to the client's encoded tokens. With matching
cancellation decisions the delivered record contents agree exactly.
Both paths returned `Прив` for the 13-byte input `Привет!` while the public
cover worker sent `hello`. A separate synthetic model exercised the
padded numerical failure. Joint timing, stops and transport still leave
the unconditional application advantage upper bound at 1.
[Record and addressed poll proof](../proof/v3-oblivious-inference/README.md#genuine-record-on-every-ordinary-return-for-an-admitted-request)

**One permitted readiness bit.** For each addressed epoch, fix one public
checkpoint before observing protected work. At a reached checkpoint the
protected functionality supplies the same bit to its simulator and the public
observer. It is one exactly when both prerequisites for that address have been
registered strictly before the checkpoint: the local authenticated client
has completed the matching receipt and the protected slot holds a genuine
padded response. Local completion means the full four-byte frame header and
32-byte digest of the authenticated response were accepted by the local
transport. Onward receipt forwarding can finish later. Only the conjunction
is public. A commit exactly
at the checkpoint misses it. Genuine padded rejection, cancellation and
failure records all qualify. An interruption that leaves no record gives
zero. A stopped execution that never reaches the checkpoint emits nothing.
There is no retry or second readiness observation. The bit can disclose an
input-dependent deadline miss. The scheduler may use the bit to decide
eligibility for that release. The checkpoint client serializes the protected commit and sampling on a
single mutex with a public absolute monotonic deadline. Two sessions with the same public prompt exercised both outcomes. The
210-second checkpoint produced one and the genuine answer. The 30-second
checkpoint produced zero and withheld the late answer. A deployment law
for the time at which the host observes the bit remains open. The one-shot
client withholds even a genuine late answer. For a profile promising an
answer on ordinary completion, deadline availability needs its own argument. [Verified checkpoint interface](../proof/v3-oblivious-inference/readiness_checkpoint.rs)

For exact observation of the readiness arrival, an inclusive window of k
possible nanosecond timestamps alone gives an optimal worst-case advantage
of 1 − 1/k. If a justified public distribution accounts for a common mass
β in every allowed conditional arrival law, the optimal bound improves to
(1 − β)(1 − 1/k). The two signed sessions exercise different public
checkpoints and do not establish a deployment value of β.
[Timing theorem and executable sampler](../proof/v3-oblivious-inference/README.md#exact-arrival-time-of-the-readiness-bit)

The fixed-work checkpoint client checks each 16-byte response body with
34 native instructions and four fixed-address reads. Independent uniform
padding after protected work has a sharp conditional timing bound. If the pre-padding time ranges over D ticks and there are W possible
offsets, D ≤ W, the exact target contributes at most D/(2W). The
deployed arrival time still requires accounting for subsequent dispatch
and observation. [Native classifier](../proof/v3-oblivious-inference/README.md#fixed-work-at-the-readiness-checkpoint) · [Time-padding proof](../proof/v3-oblivious-inference/README.md#independent-time-padding-after-checkpoint-work)

The padded notification client retains the original cutoff for eligibility
and chooses its notification target from 134,217,728 consecutive nanoseconds
starting at that public cutoff. The simulator can reproduce that target law
exactly given independent uniform bytes and successful clock setup. If the
client enters the second wait within L ns of the cutoff, the fraction of
targets already passed is at most min(1, L/134217728). The full-view bound
also depends on the earlier transcript and on actual delivery after the
target. [Native padded notification and replay](../proof/v3-oblivious-inference/README.md#padded-notification-in-the-native-client)

The prearmed client sets the kernel notification target before starting the
protected worker. Snapshot migration preserves the bit and the addressed record
for a fixed commit time. An executable simulator accepts the permitted bit
after timer expiration. The kernel target can therefore be chosen without
predicting eligibility. The joint dispatch and transport law remains open.
[Prearmed client, proof and replay](../proof/v3-oblivious-inference/README.md#arm-the-notification-timer-before-starting-the-request-worker)

For a shared adaptive Unix datagram queue schedule, the latch and simulator
produce the same queue contents and receive history at every finite prefix,
including sender stops before and after enqueue. The application still
needs the law of entry into that queue and the timing of receiver actions.
[Stopped queue proof and pressure trials](../proof/v3-oblivious-inference/README.md#checkpoint-datagrams-across-a-sender-stop)

Different sender entry times contribute to queue-history advantage only
when the queue can admit a live notification while exactly one writer has
entered. Holding the queue full until both have entered gives zero charge
for this component under a common adaptive queue driver. In one non-debug
Nitro run and one physical simulator run, each sender was observed blocked
before the receiver drained 513 fillers and obtained the zero bit. Exact
arrival times still differed. [Admission theorem and paired replay](../proof/v3-oblivious-inference/README.md#different-write-entry-times-at-the-checkpoint-queue)

The public transport simulator now authenticates a fresh measured responder
and submits fixed public cover text through the native request/receipt worker.
In the earlier externally supplied-bit profile, a positive bit could precede the cover response. The genuine positive
bit requires prior local receipt completion. A simulator for the original law
must preserve that causal order at observable cuts. The verified minimum
violation mass given just positive-bit rate p and on-time cover completion
rate q is max(0,p−q). [Executable transport and causal bound](../proof/v3-oblivious-inference/README.md#execute-the-public-transport-simulator-against-the-measured-service)

An earlier protected reference driver combined the bounded Qwen record with
the matching receipt of the public cover session. In an ordinary run it
produced one after committing 27.867 s before the cutoff and delivered the
genuine private answer while the cover sent a different prompt. The paired
latch theorem relates this rule to the genuine addressed poll. Equality of
the original transport and dispatch laws remains open. [Live reference and cutoff proof](../proof/v3-oblivious-inference/README.md#compute-the-private-record-alongside-public-cover-transport)

Under the local-receipt rule the 210-second cover run released the same
private `2 +` as the real boundary-input run. At the 30-second cutoff the
private record was ready and the cover response was still pending. The
worker later completed the receipt, and the recipient received no record.
For the joint bit and addressed poll, the verified mismatch count charges
a difference in reaching the checkpoint, or a difference in eligibility
when both reach it. A common poll state, recipient and grant are required.
In a paired test the observer held the complete receipt until it saw the
public notification. Both paths returned one and delivered `2 +`. The
cover prerequisites were registered 0.990–0.995 s earlier on the elapsed
clock. Notification arrival, later I/O and stops remain observable.
[Local receipt proof and replay](../proof/v3-oblivious-inference/README.md#one-cutoff-for-the-local-receipt-and-the-genuine-record)

A 183-second cutoff chosen before launch produced a genuine zero and a
cover one with the original reference clock initialization. Both paths
produced zero when timed from forwarding-observer startup, with private
model validation on the reference producer. Neither public observer had
begun forwarding the response by cutoff in those two runs, which forces
zero under the enrolled receipt protocol. Their public notification times
still differed. The result concerns the cutoff projection for those runs.
[Cutoff selection and clock evidence](../proof/v3-oblivious-inference/README.md#measuring-a-cutoff-without-prescribing-its-bit)

**Current result.** For the pinned borrowed-records service, the ordinary
262-round execution implements bounded Qwen generation under the native
ABI, floating-point and storage conditions. The decoder proof covers all
28 layers through canonical logits. The full real/ideal advantage upper
bound is still 1. A public instruction and address schedule for inference
leaves host-observed time, transport interruptions and addressed private
delivery to be accounted for jointly.
[Current native replay](../proof/v3-oblivious-inference/README.md#borrowed-decoder-entry-and-qkv-projections)

For the addressed output pipe the collector samples both release indices
with one three-byte draw. With uniform hidden bytes, each of the 1,048,576
pairs has equal probability. For five adaptive probes and a maximum delay
of 250 µs after each selected wake, the full-view theorem gives
`min(1, q + 5/512)`. A 1 ms allowance gives `min(1, q + 5/128)`. Each
allowance has its own q. It covers unequal dispatch times that violate
the envelope and failures to reproduce either original stopped view. A
common platform pause can be arbitrarily long when both arms still write
and close at the same times and the driver reproduces their views. The
signed run exercises the implementation. A legal simulator for the
original experiment and a deployment bound on q remain open.
[Fixed-size draw, conditional bound and signed replay](../proof/v3-oblivious-inference/README.md#fixed-size-release-draw)

A second bound uses the number of successful public wake returns at each
probe. For five probes it gives `min(1, q_order + 5/512)` with no
wall-clock lateness limit. The residual covers a disagreement on reached
public progress, stopping or other visible state, or an incorrect pipe
reply outside the two selected intervals. Thus long pauses can be included
even when the two syscalls finish at different wall times. Applying the
bound requires a common public driver with the original execution laws,
including the observer's permitted clock readings.
[Wake-order proof and kernel replay](../proof/v3-oblivious-inference/README.md#recipient-probes-by-completed-wake-count)

The staged recipient now has an executable simulator for a supplied
public wake count. It grants writes and closes once the selected callback
opportunity has completed. Its publisher uses its own release word and
public progress. The protected port supplies the genuine addressed reply.
For a common nondecreasing probe driver, only reached deviations of the real
source contribute to the five-probe residual. A two-probe diagnostic that
samples before the callback has exactly equal recipient histories for every
release word. Signed launches exercised both branches, including the
64-byte boundary input. The lockstep theorem also covers any finite sequence
of such probes when its reached public steps and pipe replies agree.
[Executable simulator and addressed refinement](../proof/v3-oblivious-inference/README.md#executable-simulator-for-a-public-wake-count)

A second executable simulator derives release progress from public EOF and
monotonic time. For one two-probe adaptive recipient, if real dispatch is
at most 125 µs late and each reached probe is less than 125 µs late in both
arms, every release word yields identical replies. Allowing 250 µs for
probes gives a sharp conditional bound of 5/2048 when the test also sees
the word after release. Both signed runs matched their simulated replies.
Only the boundary run met the wider probe window. The law of the original
host's timing and transport observations remains open.
[Clock-driven proof and signed measurements](../proof/v3-oblivious-inference/README.md#release-simulation-from-public-eof-and-monotonic-time)

The selected targets lie exactly on the public wake grid. Every stopped
prefix has identical requested deadlines for a common sequence of wake
results across tickets. The host can still observe wake completion,
scheduling latency, transport and recipient effects. Earlier versions
sampled nanosecond targets and rounded to the next grid point.
[Public wake model and kernel check](../proof/v3-oblivious-inference/README.md#public-wake-arguments-for-release)

A fourth signed launch repeated the public 64-byte prompt and fell
outside the frozen forwarding intervals at request, response, receipt
and EOF. Even a true support constraint alone gives a sharp worst-case
advantage of 1−1/N for one exact timestamp with N feasible values.
A tighter application guarantee requires a constraint on the original
joint observation laws or an enforced public observation schedule.
The unconditional V3 application advantage bound remains 1.
[Held-out timing and clock theorem](../proof/v3-oblivious-inference/README.md#held-out-public-forwarding-forecast)

A measured service now uses separate guest-clock deadlines for
cancellation (180 seconds) and response release (181 seconds). This
hides post-poll readiness differences at the gate when both executions
reach it by the second deadline. The boundary-input launch returned
the reference answer. Host dispatch, transport, deadline overruns and
recipient observations remain in the application experiment.
[Split-deadline service and proof](../proof/v3-oblivious-inference/README.md#separate-absolute-deadlines-for-cancellation-and-response)

On another split-deadline launch the request direction was half-closed
before the proxy forwarded the response. The staged recipient delivered
the genuine answer although zero receipt bytes reached the enclave.
Service confirmation therefore cannot be required for private delivery.
The poll/response projection now charges exactly the reached differences
in stopped views and permits distinct transport event histories.
[Interrupted launch and exact cost](../proof/v3-oblivious-inference/README.md#one-way-shutdown-during-the-split-response-deadline-test)

An independently clocked public-EOF recipient missed the after-write
and final pipe states in both the ordinary and interrupted split-deadline
runs when compared at the archived elapsed times. Instantaneous dispatch
at the nominal deadlines reproduced the three recorded states but
disagreed at other cuts in each run. The formal replay identifies the
entire intervals of certain disagreement under syscall timing uncertainty.
[Independent recipient and probe proof](../proof/v3-oblivious-inference/README.md#recipient-observations-from-an-independent-public-clock)

The addressed-pipe proof now recovers the write and close times
compatible with consuming reads. In a signed interrupted run the
recipient read the six-byte answer in two pieces and saw EAGAIN on the
drained pipe before EOF. The prior independent reference writer arrived
too late for the first successful read. This rules out that dispatch
sample as a pathwise match for the consuming history.
[Consuming reads, timing proof and replay](../proof/v3-oblivious-inference/README.md#inverting-consuming-recipient-reads)

**What would close the application proof.** The staged recipient now has a
simulator whose public proposal uses the host action, public state and its
own backend coin. Instantiate its transport and clock law for the pinned
service and selected launcher mode using only permitted observations.
The resulting real and ideal laws must reproduce the original execution
on each side, including transport failures, timing observations and
addressed reads. For a numerical claim, bound the probability of a
reached observable difference under those laws for every permitted
adaptive strategy. The public-EOF deadlines contribute zero extra
distance when that timestamp is already public. The pre-EOF failure
proof below identifies exactly when a recipient samples a delayed close.
Neither result supplies the distribution of public returns or actual
dispatch. [Deadline proof](../proof/v3-oblivious-inference/public_deadlines.rs) ·
[Failure comparison](../proof/v3-oblivious-inference/pre_eof_failure.rs) ·
[Recipient simulator](../proof/v3-oblivious-inference/recipient_simulator.rs)

## Experiment and observable boundary

Inherit V2's measured responder, corruption restrictions, budgets, authenticated
channel, addressed receipt rule and adaptive host with stopped-prefix tests.
Bind a new protocol version, client, model, tokenizer, enclave image and
public dimensions in the attested profile. The ideal functionality executes
the genuine bounded application and delivers the result privately to the
authorized client after the single positive checkpoint for its receipt. The simulator gets the public
profile, public session actions, V2-authorized releases and the joint checkpoint bit.
The active receipt-time profile also gives it the online receiver event defined above. There is no prepare
notification for secret completion. Public cancellation and transport stops
remain possible. The environment may act on its own private deliveries.
[Inherited application interface](security-experiment-v2.md#application-target-and-deployment-obligations)

The inherited schedule observation includes observable thread identity and
runnable, blocked and stopped events. A host-controlled relay therefore
sees its own request signal and any wait return on that relay. Trust in
the honest client does not hide relay activity. The development collector
runs the protected reference continuation alongside the relay and reads a
mounted private prompt. In the ideal experiment that computation belongs
to the protected functionality. Applying the fixture to a deployment
requires a boundary that keeps its private inputs from the host and an
account of every externally visible wake, later process start, exit and
resource effect. Enrolling a matching request wake establishes only the
ordering property of that event.
[Inherited observation boundary](security-experiment.md#exact-observation-boundary) ·
[Dispatcher relay and request wake](../proof/v3-oblivious-inference/README.md#enrolling-the-same-request-wake-on-the-genuine-relay)

The public clock sampler reads a launch record with the PID, monotonic
deadline and socket address supplied by the trusted launcher. It checks
the PID against placement and the destination against the live datagram
socket. Replay also matches the client PID and deadline to the endpoint
report. Older archived samples read the client's process environment,
which includes the role selector. Raw environment access still reveals
the role on these clients. The new clock path removes its own need for
that access. The launcher and its local evidence remain trusted. The
guest signature authenticates the service offer.
[Clock sampler](../proof/v3-oblivious-inference/placed_notification_capture.py) ·
[Client role on both paths](../proof/v3-oblivious-inference/README.md#one-client-executable-through-authentication)

The structural obligation compares two runs with the same public setup,
layout and public host actions, including a common host tape. At every
prefix, compare the retired instruction/control-flow sequence, memory access
direction, byte width and address, plus the sequence of I/O demands and
public poll points. Hide values inside trusted computation; register and
plaintext memory contents stay within the trust boundary. A public stop
cuts the trace at its actual position. Prior equal observations justify
the same next action under an adaptive policy. The full real/ideal test also
receives allowed wall-clock observations, partial I/O results, ciphertexts,
failures and addressed private deliveries as in V2. Qualify those through
platform evidence and the application reduction; structural equality by
itself only proves zero advantage for tests of that structural projection.

## Candidate execution

| Stage | Public schedule | Semantic obligation |
| --- | --- | --- |
| Request preparation | Tokenize and apply the pinned template on the trusted client. Emit a fixed-width encrypted token array with private occupancy information. Schedule the first host-visible request from a public milestone. | The client preparation uses 261 slots for the exact 69-byte template and up to 192 normalized user bytes. Preserve the original encoding and account for client preparation time, invalid input and late sends. Authenticate and validate the fixed record. Define malformed-peer behavior. |
| Prefill | Visit every prompt slot, every layer and each public tensor tile. Scan embedding rows or use an independently verified oblivious selection. Preallocate all state. | Use masked state updates on dummy slots. Logical positions, rotary lookups, last-real logits and cache writes must select the same values as the reference. Prevent indexing by secret logical position. |
| Decode | Execute both public output slots even after EOS. Read all cache slots on a fixed schedule, apply the causal and occupancy masks, and scan the entire vocabulary with fixed tie handling. | Preserve the reference's floating-point order and tie/NaN behavior. Dummy keys and values must contribute exactly as specified. Freeze private result state after EOS or cancellation. |
| Response | Store two fixed token slots with private occupancy/status; seal a fixed-width response. Detokenize on the trusted client if equivalence is established. Use a public release and cleanup schedule. | Match the reference output bytes, including special tokens and errors. Deliver once to the addressed client under its receipt rule. Account for backpressure, cancellation, deadline misses, failures and memory wiping at their observable cuts. |

The first decoder candidate schedules the genuine prompt and its feedback token
contiguously at the beginning of a public 262-round run. It finishes any
remaining rounds with token zero. The switch from prompt to feedback is
private; the decoder performs the same kind of step and scans all logits on
every round. This keeps the existing chronological KV layout and RoPE index:
both depend on the public round number. Placeholder slots occur only after
the genuine result has been retained, so attention never has to skip gaps.
The cache-lane prototype below remains useful for a design with interior
padding. [Fixed-round generation](../src/v3_decode.rs)

A public host interruption can end work at its public cut. A secret-triggered
error after admission must use the public execution envelope or carry an
explicit distinguishing charge. Cache initialization, thread dispatch, allocation,
page faults, spills, cleanup, and exception paths belong in the native audit.
The trusted client needs a public release discipline wherever its work is
visible via network timing. If a host can preempt the enclave indefinitely,
a guaranteed wall-clock completion deadline needs an additional platform
assumption or public interruption semantics.

## Evidence and next implementation step

The existing optional embedding feature scans the full table and proves
source-level access and loop-guard equality for valid tokens. The new cache
prototype scans one lane across all public positions, reads and writes each
word in order and conditionally commits a private value. It proves preservation
of every other word and equality of every prefix of completed access pairs.
The default decoder uses its existing storage layout. The checked lane is a
standalone candidate for a V3 layout. [Embedding scan](../src/embedding.rs) ·
[Cache kernel and replay](../proof/v3-oblivious-inference/README.md)

A simple full embedding scan reads 151,936 × 1,024 × 2 = 311,164,928 BF16
weight bytes per slot. This is logical traffic; cache behavior and runtime
require measurement. The fixed-round candidate reuses the production decoder step. Qualifying it requires a native instruction and address audit of the complete step and fixed I/O integration. Batch public work where it
preserves the reference arithmetic and common trace. [Model dimensions](../src/qwen3.rs) ·
[Decoder](../src/decoder.rs)

The native target must pin the compiler, emitted code, CPU and relevant
configuration. Data-dependent instruction latency, floating-point exceptional
values, speculative effects, observable counters and host scheduling require
coverage for the selected platform or an explicit limitation on the claim.
Intel documents operand-independent timing for particular instructions and
conditions; instruction selection alone does not establish wall-clock equality.
[Intel ISA guidance](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/data-operand-independent-timing-isa-guidance.html)

The V3 development image completed a non-debug Nitro session with the genuine
checkpoint. The trusted client returned `Hello!` on the public fixture
`hello`. Offline replay verified the signed offer under the pinned V3 policy
and the receipt digest of the observed 46-byte ciphertext. The 1,081-byte
request and 46-byte response match the fixed capacities. The image and
capture establish one execution. For the complete application experiment the
worst-case distinguishing-advantage upper bound is still 1. The compiled
decoder contains scalar floating-point division (at service offset
`0x47f51`), and a secret-independent cycle bound for that path remains
open. The client also tokenizes after the public handshake. Simulator
coverage of timing, adaptive stops, and addressed deliveries remains open.
[Native replay and evidence](../proof/v3-oblivious-inference/nitro-fixture/replay.json) ·
[Intel timing scope](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/data-operand-independent-timing-isa-guidance.html)

A second development image retains the final 8,192-byte key/value stack
overwrite. The native check covers every ordinary return of cache append.
Its own non-debug Nitro session produced the same private fixture output
and fixed application frame widths, and the signed offer replay passed
under the revised measurements. The two runs exercise the same public prompt.
[Revised image](../proof/v3-oblivious-inference/stack-wipe-fixture/image-replay.json) ·
[Signed session replay](../proof/v3-oblivious-inference/stack-wipe-fixture/replay.json)

For both measured binaries, the native exponential value replay checks the
source approximation on arbitrary binary32 input words, including NaNs and
saturation. The bounded softmax replay uses that result to check every score
count from 1 to 262. These numerical claims assume round-to-nearest,
ties-to-even, gradual underflow, and masked floating-point exceptions.
They address the genuine-result part of the experiment. The host timing
and stopped-prefix obligations above remain open.
[Native numerical replays](../proof/v3-oblivious-inference/README.md#native-softmax-recurrence)

The revised trusted client calls close on its relay socket immediately after
the exchange returns, before inspecting the reply, detokenizing, or opening
stdout. In a non-debug session using the stack-wipe image, the trusted
observer received the 32-byte receipt and saw socket EOF while the client's
65,536-byte stdout pipe remained full. Draining that pipe then allowed the
client to deliver `Hello!` and exit successfully. This closes the dependency
of the client's close call on private output handling. Request preparation
after authentication, elapsed time through receipt, and transport behavior
before that return remain part of the application proof.
[Compiled client check](../proof/v3-oblivious-inference/check_client_close.py) ·
[Signed transcript and observer replay](../proof/v3-oblivious-inference/reply-close-fixture/replay.json)

For the revised service, the bounded native decoder-step replay now checks
the embedding, every layer's hidden state and chronological cache, and the
final 151,936 canonical logit words against the source recurrence. It starts
with a valid BF16 decoder descriptor, in-range token, position below 262
and the active cache invariant, under the documented native ABI and
binary32 assumptions. The native generation replay establishes those entry
conditions at reset and at every call on the fixed-length successful route, follows the prompt
and feedback histories, and checks the encoded 16-byte reply for the actual
poll result. This uses valid storage and helper frame ownership, the supplied
weight bytes, and stable floating-point controls. The host-observation game
above, including timings and stopped-prefix deliveries, remains open.
[Composed decoder-step replay](../proof/v3-oblivious-inference/README.md#composed-bounded-decoder-step) ·
[Generator and fixed reply replay](../proof/v3-oblivious-inference/README.md#bounded-generation-through-the-fixed-reply)

On the pinned private client, the reply parser accepts exactly the legal
one-EOS or two-token shapes and passes their token IDs to detokenization.
The native stdout path offers the decoded slice in order and preserves
the delivered prefix across short writes. The client and model vocabulary
limits differ: 267 in-range model IDs cause a private detokenization error.
Native text conversion agrees with the streaming UTF-8 model across token
boundaries, including replacement characters and skipped special tokens.
Receipt-to-delivery timing remains open.
[Private client reply and output](../proof/v3-oblivious-inference/README.md#private-text-conversion)

The integer-divider development image replaces all five inference division
call sites. Its linked routine has the same 518-instruction public schedule
for all operand bit patterns. The quotient induction and native value replay
cover round-to-nearest-even binary32 results, gradual underflow, signed
zeros, infinities and canonical NaNs. The earlier images retain hardware
division. The new image needs its own whole-decoder trace audit and the
platform, client timing, transport and delivery obligations remain open.
[Native numerical proof](../proof/v3-oblivious-inference/README.md#all-input-native-division-result) ·
[Linked service and measured image](../proof/v3-oblivious-inference/README.md#nitro-service-with-integer-division)

The integer-divider image completed one non-debug Nitro session with the
pinned Qwen weights. On the public prompt `hello`, the trusted client
returned `Hello!`. Offline replay accepted the signed offer, verified the
receipt for the 46-byte response and rejected changes to the nonce and
signature. The observer received socket EOF before draining the client's
full stdout pipe. This supplies a genuine-result fixture for the revised
image. The worst-case advantage upper bound for the full application is
still 1. [Signed session replay](../proof/v3-oblivious-inference/integer-divider-fixture/replay.json)

The integer-divider generator has a direct private-control and address
check through both round loops. Its comparison with the preceding generator
covers reset, prompt and feedback selection, final result and cleanup.
Given matching decoder-step results and poll outcomes, the evaluator emits
the same fixed reply. The revised decoder-step contract and the host timing
game remain open. [Integer-image generator](../proof/v3-oblivious-inference/README.md#generator-in-the-integer-divider-image)

For the integer-divider image, native RMS normalization now has value and
access checks at head width 128 and hidden width 1,024. Given the correct
last-layer hidden state and live decoder frame, the checked final projection
returns all 151,936 canonical source logits. Establishing those entry
conditions for every layer remains part of the decoder proof.
[Normalization](../proof/v3-oblivious-inference/README.md#rms-normalization-in-the-integer-divider-image) ·
[Final vocabulary projection](../proof/v3-oblivious-inference/README.md#final-vocabulary-projection-in-the-integer-divider-image)

In the integer-divider image, the checked decoder entry now connects the
embedding scan and saved logits pointer to the layer driver. Native head
normalization and rotation match the source at all 262 positions. The
28-layer composition reaches the final vocabulary projection conditional
on the rebuilt attention routine's result and frame contract. This
advances genuine-result coverage. Host timing, transport stops and
addressed delivery remain open. [Integer-image layer composition](../proof/v3-oblivious-inference/README.md#integer-image-decoder-entry-and-layer-composition)

The integer-image attention replay now discharges the layer driver's
ordinary-return attention contract for the bounded cache. It verifies
grouped key and value selection, ordered binary32 score and softmax
arithmetic, accumulation into all 128 output lanes per head, and all 28
conditional branch sites. This connects the layer composition through
vocabulary projection under the documented native helper, floating-point,
ABI and storage assumptions. The worst-case upper bound for the complete
application experiment remains 1, including host-visible elapsed time,
adaptive transport stops and addressed delivery.
[Grouped-attention proof](../proof/v3-oblivious-inference/README.md#grouped-attention-in-the-integer-divider-image)

An optional trusted Linux client now buffers the prepared request behind
a monotonic target set one second after authentication. Its native control
flow gates submission on the absolute wait and keeps stdin behind
authentication. Under a common target and wake-to-observation delay,
comparing with an ideal on-time release costs at most the probability that
real preparation is late for any test of request time. The development
window has no certified worst-case readiness rate. The full experiment
still needs the host-visible timing and delivery laws.
[Trusted-client release and conditional bound](../proof/v3-oblivious-inference/README.md#absolute-request-release-on-the-trusted-linux-client)

A non-debug run with the timed client produced a genuine private delivery
under a stopped receipt. The client returned `Hello!` and sent a 36-byte
receipt frame. On the addressed enclave connection the relay forwarded 35
bytes and half-closed. The native reader requires all 36 before it can
confirm. A simulator that waits for positive service confirmation before
private delivery would miss the observed delivery in this execution.
The observer measured 1.000700266 seconds between the second handshake
forward and the first request read return for the public prompt `hello`.
This supplies one reached cut. Its probability under an adaptive host
remains unknown. The full-game advantage upper bound remains 1.
[Timed request and stopped receipt](../proof/v3-oblivious-inference/README.md#timed-request-and-stopped-receipt-on-nitro)

The timed client's delivery gate now has a native proof across arbitrary
short socket returns. It requires a full 50-byte framed response, a
successful channel open, and local acceptance of all 36 receipt bytes.
A strict local receipt prefix cannot return a delivered record. The
stopped Nitro run supplied the complementary case in which local
acceptance completed and forwarding stopped at 35 bytes. The simulator
still needs to place private delivery at the correct addressed cut using
its permitted observations. [Local transfer proof](../proof/v3-oblivious-inference/README.md#local-receipt-completion-in-the-timed-client)

At a peer return before EOF, even observing the complete receipt is
consistent with a pending client send. Under ordinary ordered close,
EOF after all 36 receipt bytes resolves writer completion. Private
delivery can still be pending. For one addressed completion bit, the
verified ticket-based predictor agrees at every adaptive poll with
probability at least 1/(B+1) when there are at most B ambiguous polls
and the other observations agree along matching histories. This
projection has an advantage bound of B/(B+1). The full application
upper bound remains 1. [Peer cursor and adaptive poll proof](../proof/v3-oblivious-inference/README.md#peer-observations-and-adaptive-receipt-polls)

Both pinned clients now have a sharp 256-byte bound for a successfully
decoded two-token record, including UTF-8 repair across token boundaries.
At an arbitrary stop an ordered private reader on the retained destination
can have consumed a prefix of the genuine decoded answer. Establishing
when that prefix appears under the adaptive scheduler and who can observe
it remains part of the full application proof.
[Timed client and private output prefixes](../proof/v3-oblivious-inference/README.md#private-output-prefixes-in-the-timed-client)

For an authorized private reader of one retained Linux pipe, an ordinary
atomic answer write reduces the uncertainty in the byte history to the poll
at which the answer becomes available. Given the genuine record in the
protected endpoint, common other observations, and at most B ambiguous polls,
the comparison matches all bytes across adaptive reads and early stops with
probability at least 1/(B+1). A separate bound covers ordered short writes.
The application experiment still requires a joint bound including elapsed
time, distinguished EOF/errors, public traffic, recipient registration and
the actual authorized ideal delivery.
[Adaptive private read proof and kernel replay](../proof/v3-oblivious-inference/README.md#adaptive-private-byte-reads)

The response-gated development service now sets a 180-second guest-monotonic
target on the full framed request. Both response writes and ordinary
full-request refusals wait for eligibility. On the measured non-debug run
the pinned client returned `Hello!`. Even the enclosing host interval,
from before forwarding the final request bytes until after reading the
first response bytes, lasted 179.997853195 seconds. The gate and the
measurement together rule out equating guest and host elapsed time in
this run. A release law still needs bounds on clock differences, computation
overruns, scheduling and transport delay, as well as intermediate host
observations and private delivery. The full application upper bound is 1.
[Service gate, native proof and hardware run](../proof/v3-oblivious-inference/README.md#service-response-release-on-the-guest-clock)

The response-gated service retains the integer-divider decoder's verified
ordinary-route numerical and architectural properties under the same entry
conditions. The ELF comparison covers 3,541 inference instruction sites and
the complete rotary table. The inlined handler still clears the decoded ID
array but returns with additional request and encoded reply copies in its
retired stack frame. These copies are within enclave memory; any native
cleanup claim for this profile must account for them.
[Response-gated decoder and handler](../proof/v3-oblivious-inference/README.md#decoder-in-the-response-gated-service)

A successor handler borrows both channel buffers. Native call arguments
show that parsing and reply encoding use the original record locations,
eliminating the two serialized copies found in the preceding frame.
The genuine-answer source proof passes for this interface and the
non-debug Nitro fixture returned `Hello!`. The 180-second guest target
exceeded its enclosing host interval by at least 2.194587 ms. The rebuilt generator retains its fixed 262-call schedule and genuine
reply selection under the decoder-step contract. The native BF16 normalization
check covers both public widths. Native correspondence for the rebuilt
decoder driver remains open. The full application advantage upper bound remains 1.
[Borrowed records and hardware replay](../proof/v3-oblivious-inference/README.md#borrowed-request-and-reply-records)
[Generator and normalization checks](../proof/v3-oblivious-inference/README.md#borrowed-record-generator-and-normalization)

For admitted tokens, native decoder entry in the borrowed-record image
reaches the verified full embedding scan. The rotary row address matches
the public position at all 262 rounds. Given each layer's entry state, the
first normalization and three attention projections receive their expected
weights and buffers at all 28 layer indices. Across all 7,336 position–layer pairs the native driver now checks
16 query and eight key heads, then carries their results through the
chronological cache, grouped attention, feed-forward computation and
successive layer entries. The final projection and canonicalization match
the source logits. The ordinary decoder-step contract used by the padded
generator holds under the documented ABI, floating-point and storage
conditions. The session replay checks construction and the floating-point
gate. The full application advantage upper bound remains 1 because the
joint host timing, adaptive scheduling and addressed-delivery laws are open.
[Borrowed decoder entry and projections](../proof/v3-oblivious-inference/README.md#borrowed-decoder-entry-and-qkv-projections)

The borrowed service samples cancellation after generation and before
waiting for the guest response deadline. Even when both executions finish
in time for the same first-response timestamp, their polls can see different
transport state. A checked joint bound covers the first response timestamp
and the poll acceptance bit at adaptive private observation cuts. It charges
each coupled execution pair at most once across all queries. Applying the
bound requires a permitted simulator and the actual joint law of the
poll, transport, response time and private-status availability.
[Stopped timing and cancellation proof](../proof/v3-oblivious-inference/README.md#cancellation-sampling-and-the-response-deadline)

The timed-poll successor shares the 180-second guest deadline between
cancellation sampling and response release. Its compiled handler waits
before the poll, so on-time decoding can finish at different times without
moving the poll before the target. The native comparison transfers the
borrowed service's inference result across all 4,011 instruction sites.
A non-debug session returned the genuine fixture answer. Its host interval
enclosing the guest wait was 179.997710121 seconds. Scheduling after the
target, late computation, intermediate observations and addressed delivery
still require a joint law. The full advantage upper bound remains 1.
[Shared deadline and signed hardware replay](../proof/v3-oblivious-inference/README.md#shared-guest-deadline-for-cancellation-and-response)

For the completed timed-poll fixture, any zero-additive-error relative
clock-rate cap must allow at least 12.7217 ppm guest excess. Under an
illustrative cap of 20 ppm the verified host-time interval containing the
poll has width 1,310,049 ns. Deployment still needs a justified clock
envelope. Translating that interval into a distinguishing-advantage
charge requires the coupled observation laws at reached cuts.
[Clock envelope and exact replay](../proof/v3-oblivious-inference/README.md#inferring-a-poll-interval-from-a-completed-run)

The timed-poll image also returned genuine private output in a non-debug
session where only 35 of the 36 receipt bytes reached the addressed
VSOCK. Its native confirmation gate requires all 36 under ordered socket
semantics. Work padding and the shared deadline therefore still require
a delivery rule that accounts for local receipt completion independently
of remote confirmation, including prefixes before orderly EOF.
[Stopped receipt and native proof](../proof/v3-oblivious-inference/README.md#stopped-receipt-on-the-shared-deadline-image)

At B adaptive observation cuts, one independent uniform ticket predicts
the joint history of local receipt completion and private output availability
with probability at least 2/((B+1)(B+2)). The proof uses their order on the
client and permits either event to remain pending. Applying this component
bound to the application requires matching the other observations along
the shared prefix and implementing the predicted delivery via the permitted
ideal interface. [Joint delivery proof](../proof/v3-oblivious-inference/README.md#joint-prediction-of-local-receipt-and-private-output)

The scheduled delivery now invokes the inherited addressed ideal poll.
It can release a queued record once, to its owner, after genuine protected
writer completion. For the private return history alone, one independent
ticket matches with probability at least 1/(B+1), conditional on the common
queue and reached writer-readiness premises. A full application coupling
must establish those premises alongside the public transfer and timing
history. [Scheduled ideal poll and controls](../proof/v3-oblivious-inference/README.md#scheduling-the-inherited-addressed-ideal-poll)

The fixed-width producer and client text-decoding contracts now feed the
ideal receipt queue directly. With the same weights, request and cancellation
decision, independent genuine evaluations agree on all 16 response bytes.
Matching publication on a fresh address then produces equal queues of
rendered private text from the same prior state. This removes the separate
post-publication queue equality premise from the delivery theorem. Matching
the reached publication, writer readiness and host observations still
requires a joint execution argument.
[Protected submission and delivery](../proof/v3-oblivious-inference/README.md#producing-the-protected-delivery-record)

For one addressed delivery, the exact matching-ticket count now covers
independently stopped or suppressed publications and arbitrary reached
writer readiness. It can be zero. Under common request and weights, two
present genuine entries necessarily contain equal text even if the
cancellation decisions were allowed to differ. The test bound charges the
union of private and public discrepancies on the same ticket. Evaluating
it for the application still requires the joint execution laws.
[Exact stopped-history probability](../proof/v3-oblivious-inference/README.md#exact-private-delivery-probability-at-a-stopped-history)

An exact ticket interval now covers joint public and private histories when
the environment adapts to both and can stop after any round. Its weighted
width yields a stopped-test bound for coupled transport backends that do
not inspect the private threshold. Late public differences are covered
even after the client receives its private text. Establishing that the
backends reproduce the release's transport and timing laws remains open.
[Adaptive joint-history theorem](../proof/v3-oblivious-inference/README.md#adaptive-joint-public-and-private-observations)

On a further non-debug run the observer found the private pipe full at
socket EOF and measured all six answer bytes after the drain. The resulting
host-time interval from local receipt completion to atomic answer availability
was 23,483–726,426 ns. For the six modeled status polls on this trace, a
scheduler withholding delivery through observed EOF matches six of seven
uniform thresholds given the same public returns, the same private record,
and writer readiness at the final probe. The deployment distribution over
public transport and private recipients remains unresolved.
[Hardware evidence and conditional replay](../proof/v3-oblivious-inference/README.md#hardware-bracket-for-private-pipe-availability)

A peer can also defer its EOF read until it has received the private answer.
A simulator that requires observed EOF before enabling delivery assigns zero
probability to this ordering on every tape. A fresh run on the timed-poll
image records the ordering. Randomizing the release decision gives a sharp
1/2 match floor in the checked two-poll model when both schedules share the
first public view and the protected writer is ready. The deployment
advantage bound remains 1. [Read-first replay and policy proof](../proof/v3-oblivious-inference/README.md#private-output-before-the-peer-observes-eof)

For a retained atomic pipe recipient, differing receipt completion times
during backpressure can be hidden through a common admitted output write.
The new proof preserves custody of the genuine record and compares each
addressed read, including open-empty and closed-empty returns. A kernel
replay showed that a partial page drain can leave a bounded write blocked
even when nominal free capacity suffices. Applying the result requires
coupling the actual write-admission, close, public timing and read events.
[Retained pipe and kernel replay](../proof/v3-oblivious-inference/README.md#addressed-receipt-handoff-to-a-retained-output-pipe)

For ordinary atomic private writes of up to 256 bytes, page-slot occupancy
and remaining mergeable tail space determine the modeled admission cutoff.
Equal cutoffs suffice for agreement at every bounded length, even with
different page layouts. The kernel replay checked 197,376 layout/write
combinations. Release analysis still needs the reached layouts, wakeup
and scheduling times, and their joint law with the public socket returns.
[Bounded page-admission proof](../proof/v3-oblivious-inference/README.md#page-occupancy-and-bounded-pipe-writes)

For a shared private record and open pipe, the two atomic output writes
may occur at different times. With common public behavior between writes,
a nonempty answer changes the adaptive read history exactly when the
addressed byte demand exceeds the old unread prefix during that interval.
Otherwise the later authorized write can restore the same endpoint state.
Bounding this event under the actual coupled schedule remains open.
[Observable write timing](../proof/v3-oblivious-inference/README.md#when-a-difference-in-output-write-times-is-observable)

For a recipient with access to its Linux pipe descriptor, a buffered prefix
can hide an earlier output write from reads and still expose it through
FIONREAD. The adaptive probe theorem characterizes exactly which mixed
read, readiness and count histories agree between two open-pipe writes.
A deployment bound must therefore account for metadata probes available
to the recipient during any skew in write admission.
[Pipe metadata theorem and replay](../proof/v3-oblivious-inference/README.md#observable-pipe-metadata-during-output-padding)

The absolute-poll service gives the kernel the same guest-monotonic
deadline for cancellation and response release, including across signal
interruptions. This removes the extra relative sleep caused by a pause
between sampling the clock and entering or restarting the wait. Verus
characterizes exactly which common dispatch opportunities expose different
entry times. Coupling guest clocks, dispatch, transport and recipient
observations in the application experiment remains open.
[Absolute deadline and timing proof](../proof/v3-oblivious-inference/README.md#absolute-deadline-for-the-service-poll-and-response)

The trusted client's one-second request gate now has a host-only release
bracket. In eight archived loopback exchanges, its measured excess over
one second was at most 721,883 ns. This bounds preparation lateness,
dispatch and first-read transport together for those inputs and schedules.
For the separate guest gate, a 12 ppm rate allowance with zero additive
slack is incompatible with one recorded timed-poll execution. The full
application bound remains 1.
[Host timing budget and guest clock evidence](../proof/v3-oblivious-inference/README.md#host-clock-budget-for-the-first-request-byte)

The finite-law theorem now derives the exact distinguishing advantage
from independent executions of the stopped joint game. For the ordinary
pipe-read interval with a common record and public backend, changing the
probability of an early write from p to q gives exact advantage zero when
the backlog hides the write and |p − q| otherwise. The full-game formula
uses complete histories including addressed replies. Its deployment value
still needs the original real and ideal laws under the same causal policy.
[Joint history distance and delivery probabilities](../proof/v3-oblivious-inference/README.md#exact-distance-between-stopped-joint-histories)

For the single ready, fitting output write, V3 now has a public minimax
choice of early-write probability. If the two write histories are
observable and the unknown real probability lies in [L, H], the midpoint
gives tight worst-case advantage (H − L)/2 under common within-order
histories. The full interval gives ½ using one fair bit. With conditional
joint-history distances at most ε, the fair-coin bound becomes (1 + ε)/2.
Deployment still requires a causal realization of the conditional laws,
including clock, transport and private delivery behavior. The full
application upper bound remains 1.
[Release probability proof](../proof/v3-oblivious-inference/README.md#choosing-a-release-probability-from-public-bounds)

The private write proof now follows mixed reads, count queries and
readiness polls through the delayed write and an arbitrary common
continuation on the rejoined state. Its midpoint-ticket bound is
Pr(exposure) × (H − L)/2 under a common setup law. A separate page
theorem identifies exactly when unread bytes can agree at catch-up while
a later write still depends on Linux page geometry. The deployment
probability and the joint timing law remain open.
[Stopped-history bound and page replay](../proof/v3-oblivious-inference/README.md#rejoining-the-joint-execution-after-a-delayed-write)

After the final answer append, differing pipe page layouts contribute
zero distinguishing advantage to the modeled reader suffix given equal
unread bytes and common public and last-writer closure schedules. The
pinned client leaves its answer loop on a full successful write and
closes its duplicate output descriptor. Closure of the last writer
remains independently observable through hangup or an empty positive
read. The full application upper bound remains 1.
[Final-write and reader-suffix evidence](../proof/v3-oblivious-inference/README.md#reader-observations-after-the-final-answer-write)

For the reader suffix, public machines and last-writer close schedules
can now differ. The stopped test's acceptance gap is bounded by the
probability of a reached public difference or a probe that exposes
unequal close states, counted once at the first difference. This result
requires equal unread bytes at entry and a coupling of the original
suffix laws. It removes the requirement to synchronize every closure.
[Adaptive reader bound](../proof/v3-oblivious-inference/README.md#bounding-observable-last-writer-skew)

A non-debug run now separates admission of the private answer from closure
of its last output writer. After draining the backlog, the recipient
observed all six answer bytes buffered while the pipe remained open.
Closure followed admission by 13,643 to 521,326 ns on this execution.
An ideal that combines the sole append and last close assigns zero
probability to that observation. The general V3 proof must retain separate
events or charge their observable discrepancy.
[Native closure measurement and exclusion proof](../proof/v3-oblivious-inference/README.md#last-writer-observed-open-after-the-answer-arrived)

A retained pipe write descriptor gives the ideal reader a causal closure
rule based only on public release. In the reader suffix with common public
behavior and actual holder release, its test advantage is bounded by the
probability that application writers outlive the release. This replaces
a requirement to reproduce individual early exit times. Equal unread bytes
at entry, final-answer admission, release timing across arms and other
public observations still require application evidence.
[Retained-writer bound](../proof/v3-oblivious-inference/README.md#padding-final-closure-with-a-retained-writer)

The retained-writer launcher ran against the measured client and non-debug
enclave. The client returned its six-byte answer and exited at least
998.116 ms before the holder closed. The recipient saw an open pipe after
client exit and hangup after release. Holder closure was 89.116 to
109.303 µs late on the observer clock. This is one schedule; its lateness
cannot supply the deployment's timing distribution.
[Retained writer replay](../proof/v3-oblivious-inference/timed-poll-held-writer-fixture/replay.json)

The staged-output proof covers both answer availability and final closure
from publication of the genuine addressed record. Early differences in
protected completion are hidden until a public write opportunity that
can admit the record. Under separate public and dispatch schedules, the
bound charges a reached public difference, asymmetric admission or a
probe exposing unequal closure. A distribution for these events and
the application prefix before publication remains necessary.
[Staged-output bound](../proof/v3-oblivious-inference/README.md#staging-the-private-answer-until-a-public-write-opportunity)

The successful-publication composition derives matching private text
from genuine Qwen results on the same request and weights. In a signed
non-debug run the launcher held the answer for nearly one second while
the recipient pipe was empty and open, then wrote it within 110.422 µs
of the public write target. The separate close was within 115.646 µs of
its target. These intervals apply to the recorded run. The full-game
deployment upper bound remains 1.
[Staged recipient replay](../proof/v3-oblivious-inference/timed-poll-staged-output-fixture/replay.json)

The staged recipient now covers terminal outcomes with or without an
answer. Independent failures, cancellation and publication decisions
contribute to the comparison through the bytes actually appended,
public differences and observable closure. Under common terminal timing
and public behavior, an empty successful result and a failed child have
identical recipient-pipe histories. A pinned-client missing-offer run
and a partial-stdout control exercised the failure path through closure.
The distribution of public behavior and dispatch under the complete
real and ideal executions remains unresolved.
[Terminal recipient proof and run](../proof/v3-oblivious-inference/README.md#terminal-failures-and-empty-successful-answers)

The comparison can now begin while both recipient pipes are waiting
for a protected result. It tolerates different publication rounds and
stops before resolution. A protected completion in one run does not
itself count against the bound. A public difference during that prefix,
different bytes appended, or an observed difference in closure can
count. The pinned client exhibited the modeled open, empty pipe before
the offer was available. A non-vacuous full application bound still
requires a bound on these events for the original execution laws.
[Waiting-prefix and finite-law theorem](../proof/v3-oblivious-inference/README.md#starting-the-comparison-before-protected-publication)

The finite-law proof now decomposes exact stopped-test advantage into
nonnegative increments for public returns and addressed private replies.
It preserves their correlation with the full preceding history. A
conditional discrepancy on a branch costs at most that discrepancy times
the mass still common to both arms on the branch. The calculation is
available for independent real and ideal law tables. Their deployment
values remain unknown.
[Exact prefix accounting](../proof/v3-oblivious-inference/README.md#exact-advantage-gained-at-each-observable-round)

Independent private offsets for the staged write and close targets give
a conditional numerical bound. With contiguous 256 ms windows and both
base displacements at most 1 ms, the exact target-law contribution is at
most 511/65,536. The staged-game theorem adds discrepancies on matching
targets, including earlier public returns and actual dispatch differences.
A full deployment number still needs the base-displacement and residual
bounds for the original coupled laws.
[Randomized deadlines and conditional bound](../proof/v3-oblivious-inference/README.md#randomized-write-and-close-deadlines)

A second launcher mode computes the write and close targets directly from
the recorded client socket EOF return. When this timestamp belongs to the
public experiment, revealing either target adds zero distinguishing
advantage at every stopped prefix. The nominal deadline result needs no
timing-skew or randomness assumption. Actual dispatch, private readiness
and the public EOF time itself still enter the full application bound.
[Public EOF deadlines](../proof/v3-oblivious-inference/README.md#deadlines-derived-from-the-public-socket-eof)

After an armed collection timeout the launcher holds the empty recipient
pipe through its close opportunity, even if the child remains alive.
Verus connects that suffix to the terminal no-answer game and compares it
with an opposite arm that can still deliver a genuine answer. A concurrent
reader exercised the transition with partial child output and a later
successful exit. [Post-EOF collection timeout](../proof/v3-oblivious-inference/README.md#collection-timeout-after-socket-eof)

On forwarding failure before the client EOF, the staged observer retains
the empty recipient writer until its public session deadline, independently
of waiting for the child to be reaped. A stopped-history proof charges
a delayed failure closure when a recipient probe can see it and preserves
genuine delivery on the opposite arm. A pinned-client loopback run observed hangup
while subprocess cleanup was held. [Pre-EOF failure](../proof/v3-oblivious-inference/README.md#forwarding-failure-before-the-client-eof)


A single staged-recipient simulator now handles pending sessions, public
EOF and deadline expiry without selecting a branch using private child
completion. The protected functionality retains the genuine result and
addresses its own replies. Verus bounds stopped-test advantage against
this simulator by the reached discrepancy mass under a coupling with the
original marginals. For two pre-EOF paths the first differing observation
also covers unequal tape lengths and early environment stops. In a
loopback comparison, the pinned client's failure pipe and an independently
timed empty reference pipe agreed at both sampled cuts.
[Simulator proof and control](../proof/v3-oblivious-inference/README.md#public-simulator-for-the-staged-recipient)

The pinned service also returned the reference two-token answer on a
64-byte prompt. Across three distinct non-debug launches its encrypted
application frames kept their widths. Relative to challenge forwarding,
the 64-byte case fell between two runs of the same five-byte prompt at
every recorded forwarding milestone and client EOF. The smallest
constant-target error on those observations was 2.247305 ms. Allowing
each forwarded frame to wait for its complete receive gave 2.203685 ms
on the six subsequent sends. These sample fits leave the original timing
law and the unconditional advantage bound open.
[Signed runs and timing calibration](../proof/v3-oblivious-inference/README.md#calibrating-the-public-forwarding-clock)

For the dispatcher cover, the protected producer now starts after the
relay has sent the complete encrypted request. The successful native
authentication branch precedes request preparation in both pinned client
binaries. The synchronous-startup replay checks the decoder startup between the
last request send and first response receive. This places private startup
outside the earlier forwarding events, and inside a later interval the
host can time. The full stopped-history advantage bound remains 1.
[Request-gated startup and timing](../proof/v3-oblivious-inference/README.md#starting-protected-computation-after-public-request-forwarding)

The asynchronous cover now returns control to the relay after signalling
a waiting worker. Its measured response read began 11.287 ms before
decoder startup completed. The stopped-view proof charges any observable
unmatched worker wake even after the public read states agree. Closing
the deployment bound still requires comparing host-visible wake,
contention and timing histories across executions.
[Asynchronous startup proof and replay](../proof/v3-oblivious-inference/README.md#letting-the-relay-read-while-the-protected-decoder-starts)

The reserved-worker profile moves private Qwen inference into a prestarted
process. The public request signal grants work directly. The relay can
begin receiving the response before private computation finishes and
observe public EOF before collecting private results. On this machine
the worker locked 1.261 GB before admission and ran on a physical core
excluded from the relay. All allowed relay CPUs still shared its
last-level cache and NUMA node. Under isolation of public transition
inputs, Verus proves the relay projection unchanged by arbitrary private
steps at each stopped prefix. A deployment justification for those
inputs, including their timing, remains open. The unconditional
application advantage upper bound is 1.
[Reserved-worker proof and non-debug replay](../proof/v3-oblivious-inference/README.md#preallocated-qwen-worker-on-a-separate-physical-core)

The standby supervisor additionally restricts worker memory allocation to
one NUMA node. Before admitting a request it checks the worker cgroup's
effective node mask and per-node anonymous byte counts against the model
and workspace sizes. Replay can require this memory to be on the worker
CPU's node. The remaining isolation assumption concerns what a host or
relay can observe during execution, including changes to its clock and
I/O outcomes from shared resources.
[Memory placement evidence](../proof/v3-oblivious-inference/README.md#worker-memory-placement-before-admission)

For finite stopped execution laws with rational weights, the relay proof
also preserves a statistical bound. If every public-tape test has
acceptance-probability gap at most ε, every test of the resulting modeled
relay state has gap at most ε. This holds across different numbers of
private steps and does not require a run-by-run pairing. The tape law and
any remaining host and addressed observations still need deployment bounds.
[Marginal relay proof](../proof/v3-oblivious-inference/README.md#relay-bound-from-the-two-stopped-trace-distributions)

The retained-worker profile lets the relay receive the genuine record
while the private worker keeps its model and workspace locked through
public EOF. An ordinary worker exit now requires a separate supervisor
signal. Once the worker is waiting for it, the modeled exit timestamp
depends on that signal and the remaining teardown delay. Matching those
two quantities removes the private wait-entry timestamp from the stopped
exit view. The host can still observe the handoff and the timing of the
supervisor and kernel.
[Worker retirement model and evidence](../proof/v3-oblivious-inference/README.md#holding-the-worker-reservation-through-public-eof)

At every stop strictly before public EOF the modeled ordinary gated
exit is absent, giving that observation zero advantage on gated paths.
For later stops, the finite-law bound adds the real and cover
probabilities of a late or absent worker wait to the reference
exit-timestamp gap, counting lateness only once the reference exit
would have been visible. The application bound remains 1.
[Stopped exit bound](../proof/v3-oblivious-inference/README.md#holding-the-worker-reservation-through-public-eof)

The EOF-triggered profile places a nonblocking one-byte retirement write
in both collectors after public EOF and before the subsequent join. Both
relay CPU masks are sampled before admission. Both designated retirement
readers can now be waiting on the same numbered CPU before their public
clocks start. This closes a specific distinction in the developer
profiles. If entering the designated retirement read is visible, the
earlier prearmed-genuine, grant-dependent-cover combination exposes a
predicate with advantage 1 on admitted runs. For the new pair, the
predicate that this read has been entered has advantage 0 at every stop
on or after clock start. Exact entry times, read returns, private record
handoff, resource contention and the owner's final join remain visible
to the extent allowed by the host boundary. The unconditional application
upper bound remains 1.
[Prearmed worker, protocol and finite-law proof](../proof/v3-oblivious-inference/README.md#prearming-the-protected-retirement-read)

The scheduled-retirement variant holds the reservation until a target
100 ms after public EOF. A supervisor issues SIGKILL through a pidfd at
its first scheduled opportunity after that target. The relay can finish
without joining private work. In the enrolled host experiment, an
independent tracer observes command acceptance. Feeding that same event
to the simulator at the same observation adds zero distinguishing
advantage at every stopping prefix. This result concerns the projection
of a given host history. Comparing the two histories still requires bounds
on command timing, process exit, resource reclamation, and interference
before retirement. The full application upper bound remains 1.
[Scheduled retirement and replay](../proof/v3-oblivious-inference/README.md#fixed-cleanup-opportunity-after-public-eof)

The paired genuine and cover runs both delivered `Прив`. Kernel
acceptance fell in disjoint time intervals relative to their targets.
In a separate intervention, the granted worker remained stopped with
1,263,632,384 locked bytes at cleanup. The local receipt had completed,
the checkpoint bit was zero, and retirement proceeded without a private
answer. These cases exercise the implementation's two outcomes. They
provide no probability law for host-observed timing or resource use.
[Positive pair](../proof/v3-oblivious-inference/dispatcher-cover-scheduled-retirement-fixture/comparison.json) ·
[Interrupted run](../proof/v3-oblivious-inference/dispatcher-cover-scheduled-held-fixture/replay.json)

The current genuine reservation receives the same one-byte work grant as
the addressed reservation after a complete forwarded request. It computes
on a fixed public input. The genuine client still obtains its answer
from the enclave. For each stopped run, grant acceptance implies that the
request was forwarded, and entry into the response read implies grant
acceptance. Under any finite coupling satisfying that order, adding
the grant-presence bit to a stopped host view gives a test-advantage
upper bound equal to the probability of the union of two events: the
underlying public views already differ, or the request has been sent
and the response read has yet to start in the genuine view. This bound
permits host-chosen stops. A host can deliberately stop in that interval.
Exact grant timestamps, record handoff, resource use and other private
effects still require their own stopped-view comparison.
[Matched grant implementation and proof](../proof/v3-oblivious-inference/README.md#matching-the-reservation-grant)

The public-grant variant lets the host choose grant, delay, or stop at
request forwarding. A shared host policy and random tape produce the same
choice at identical public histories. The simulator reads the enrolled
host's observed decision and write outcome from the same append-only
history. Thus the proof requires no distribution for the host's choices.
A successful grant precedes startup wake in both arms. Differences in
the underlying return time, write result, wake and subsequent private
effects remain chargeable. The fixed-round worker also uses the service's
262-round decoder on a fixed-width request. The full application bound
remains 1.
[Public action, prefix proof and worker boundary](../proof/v3-oblivious-inference/README.md#host-selected-grant-delay-or-stop)

With a 10 ms public delay, both fixed-round reservations completed and
both clients released `Прив` on their 210-second checkpoints. The
kernel-relative grant intervals overlap in this pair. Each simulator saw
a pending grant until the relay recorded its actual successful write.
The [paired replay](../proof/v3-oblivious-inference/dispatcher-real-public-grant-fixed-fixture/comparison.json)
records the observed grant, wake and retirement evidence.

The pinned fixed-round reservation now has a machine-code check for both
wire codecs. Their control flow and effective addresses are public for
every input record and private reply at fixed public bases. The worker
also shares the audited service's machine instructions across the checked
embedding-scan, matrix-vector and outer generation-loop spans. This
narrows the structural obligation for the reservation. Attention,
linked arithmetic helpers, host interference and the end-to-end timing
law still require evidence. [Worker ELF check](../proof/v3-oblivious-inference/check_fixed_worker.py)

The reservation's native attention checker now follows branches and
addresses to return or bounds-error entry with private tensor values
and common public layout and metadata. It checks the worker's exponential
and square-root helpers directly and matches their instructions and
constants to the split-deadline service. The worker's hardware divides,
GNU libc memset, execution after a bounds error and host-visible timing
still need separate treatment. [Worker assurance and scope](../proof/v3-oblivious-inference/README.md#host-selected-grant-delay-or-stop)

The integer-divider reservation is an additional musl build. Its 15 native
inference symbols match the earlier audited integer service across 3,541
distinct instruction sites. The worker's linked divider passes the binary32
value and instruction-schedule replay. This removes hardware floating-point
division from that worker. Actual host-visible resource use, syscall
timing, partial delivery and exit still determine the deployment bound.
[Build and machine-code evidence](../proof/v3-oblivious-inference/README.md#integer-division-in-the-reserved-worker)

**Development trust boundary.** For the enrolled Cyrillic fixture, the
genuine arm reserves a worker with the public shadow prompt `hello`. The
cover arm reserves a worker with the private prompt `Привет!`. Encoding
them with the pinned worker gives distinct 1,052-byte envelopes. Their
SHA-256 digests begin with `99a31542` and `51cc42db`, respectively.
For a view that includes the supervisor's mounted input at successful
reservation, the two projected laws are different point masses. Their
total variation distance is exactly 1, already before the grant and
checkpoint. This conclusion concerns the fixture at that boundary.
The relay-only view excludes the mount and still needs a bound on observable
effects. A proof against the privileged host requires a deployment that
keeps the envelope and its processing inside the protected boundary.
[Reservation setup](../proof/v3-oblivious-inference/session.py) ·
[Worker mount](../proof/v3-oblivious-inference/standby_worker.py)

A second reproducible worker build uses the dispatch service's borrowed
record interface. The native comparison against the executable in the
dispatcher's measured image now matches all 15 inference symbols,
including attention, normalization and the linked integer divider. The check covers 4,011 instruction
sites and the linked implementations of memcpy and memset. The worker
uses a different wrapper, private stop policy and host execution environment.
[Dispatch-service comparison](../proof/v3-oblivious-inference/check_integer_worker.py)

**Trusted-client admission variant.** A prestarted worker can now receive
the entire bounded request in a single private Unix datagram on the trusted
client machine. Its first exact-width packet authorizes evaluation. Verus
proves at-most-once evaluation and reconstructs authorization at every
stop from publication and retirement, provided publication itself is in
the public history. A send command alone still leaves an interval before
its observed return where the receiver may already have started. The local
worker and admission sender are implemented. The split deployment still
needs to bind their event to the public dispatcher and keep the private
record latch and recipient handoff inside the trusted boundary. The full
application advantage upper bound remains 1.
[Proof, native audit and replay](../proof/v3-oblivious-inference/README.md#trusted-client-datagram-admission)

The split cover client now binds mailbox admission, the receipt ticket,
and the addressed release to fresh local endpoints for one invocation.
Its admission cue follows a successful authenticated request-frame write.
The owner holds the private worker record, latches readiness once at the
local receipt cutoff, and decodes for the recipient only after successful
dispatcher completion. A dedicated command descriptor controls worker
retirement. This integrates the formerly standalone mailbox on the trusted
client side. The physical separation of that machine and the adversarial
relay, their respective clock and I/O outcomes, and their coupling to the
genuine application remain deployment obligations.
[Integrated client and trusted owner](../proof/v3-oblivious-inference/README.md#mailbox-admission-in-the-addressed-dispatcher-client)

The host-granted variant authorizes a single evaluation once the trusted
client completes its authenticated request write and the enrolled host
grants work. The simulator receives the same public grant outcome. Verus
proves this authorization rule for every finite prefix of the owner model.
A live Qwen epoch with a separate relay process exercised the rule through
addressed delivery and public retirement. Timing, worker wakeups, resource
contention and actual exit under adaptive host stops still require a joint
execution bound. The full application advantage upper bound remains 1.
[Owner theorem](../proof/v3-oblivious-inference/mailbox_owner.rs) ·
[Host-granted epoch](../proof/v3-oblivious-inference/dispatcher-mailbox-host-grant-fixture/owner.json)

For a host stop selected before the dedicated grant write, the owner proof
now gives zero evaluated inputs for every prefix, regardless of private
wakeups. The owner enables registration only after its private datagram
publication succeeds. With no grant it cannot latch a positive readiness
bit or deliver a record, even if a candidate is already queued. Two signed mailbox runs exercised a delayed stop after
the authenticated request. Each emitted a zero notification. Ordinary
native relay exit was observed 181.064 s after the stop in one run. With an
explicit stop signal to the launcher's dedicated relay handle, independent
relay exit was observed 0.582 ms after the stop in the other. Actual signal
returns, exits and subsequent client dispatch still belong to the stopped
view whenever the host observes them. The full application advantage bound
remains 1. [Stop proof and both replays](../proof/v3-oblivious-inference/README.md#host-stop-before-the-mailbox-grant)

For the trusted mailbox owner, the disclosed bit and a matching dispatcher
join result determine eligibility. At arbitrary stopped prefixes with the
same two observations, selection differs exactly when eligible and only
one owner has consumed the slot. This internal state can affect subsequent
recipient I/O. A signed positive epoch recorded 3.575 µs between the join
and take samples. The joint law of these observations, subsequent output
and other host-visible effects remains open. [Selection proof and measurement](../proof/v3-oblivious-inference/README.md#selection-after-client-exit-at-a-stopped-mailbox-epoch)

For a single genuine answer on a dedicated Linux byte-stream pipe, the
mailbox proof now follows adaptive recipient reads, count queries and
readiness probes through their first differing reply. Only a sampled
difference in unread data or observable last-writer closure changes these
reply values. A mismatch in the trusted owner's internal take is
insufficient by itself. Elapsed time and failure laws remain open.
[Recipient pipe theorem and kernel checks](../proof/v3-oblivious-inference/README.md#mailbox-recipient-pipe-at-an-adaptive-stop)

The mailbox recipient bound now includes observed timing and errors in
the same adaptive transcript as bytes and readiness. For any finite
coupling realizing both original marginals, every test has advantage at
most the mass fraction of pairs reaching a first differing observation.
Verus also checks sharpness over the modeled laws. Even when both pipes
are empty and all calls remain pending, disjoint observed timestamp laws
allow advantage 1. The deployment's shared mass remains unestablished.
[Joint transcript theorem](../proof/v3-oblivious-inference/mailbox_pipe.rs)

For a fixed adaptive mailbox reader, the two finite execution laws can now
be evaluated independently. Its optimal terminal distinguishing advantage
equals one minus their normalized overlap on complete views, including
its own coins. Positive certified overlap for a reader is sufficient to
give that reader a bound below 1. A full application bound needs uniform
coverage of the permitted strategies, host observations and bounded inputs.
[Exact mailbox distance](../proof/v3-oblivious-inference/mailbox_laws.rs)

For finite action-aware tape laws and a finite probe budget, Verus now
computes the worst adaptive reader from the observable branches and proves
that its score is attained. This removes the need to nominate a particular
probe strategy for that finite game. A uniform deterministic-reader bound
also covers readers using coins sampled from the same distribution in the
two experiments. The deployment still needs evidence that the inputs to
this calculation cover the actual host interface and execution laws.
[Optimal reader theorem](../proof/v3-oblivious-inference/mailbox_policy_law.rs)

For a specified probe menu and budget, the adaptive bound can use
independently certified portions of unequal mass in the two arms. The
remaining executions can behave arbitrarily. The unavoidable classification
error on those certified portions, divided by full arm mass, gives the
overlap guarantee for every reader. No positive value for the full
deployment has yet been established. [Partial-law certificate](../proof/v3-oblivious-inference/README.md#partial-law-certificate-for-every-adaptive-mailbox-reader)

The same relay collector has now observed public EOF before the 210-second
cutoff on both a genuine Qwen request and a mailbox cover request with an
immediate public grant. Both addressed clients returned `Прив`. The genuine
worker calls `close` on ordinary protocol return, so its code permits this
early EOF. The samples resolve an ordering question but leave the
worst-case application advantage bound at 1. Certifying overlap still
requires a lower bound on the probability of matching the joint host view,
including timing and worker effects, across the allowed inputs and host actions.
[Measurements and binary check](../proof/v3-oblivious-inference/README.md#comparing-public-eof-with-the-same-relay-observer)

A genuine signed-service run now pairs the mailbox cover run with a prestarted
worker on both trusted clients. Each used the same pinned worker and weights,
published one fixed-width request after a public grant, and reaped the worker
after EOF-triggered retirement. The genuine shadow used the public prompt
`hello`. The genuine client and cover recipient both returned `Прив`.
This removes the presence of a worker on only one side of this comparison.
Wake timing, shared resource effects, failure histories and the joint
stopped-view law remain open. [Capture, native check and measurements](../proof/v3-oblivious-inference/README.md#genuine-and-cover-runs-with-a-prestarted-mailbox-worker)

Verus establishes exactly when removing the cover owner's local request
guard preserves every modeled prefix. A public grant can arrive first,
but if the encoder completes before the trusted request cue, a grant-only
owner can authorize an evaluation that the guarded owner withholds. The
guard stays in place. The genuine shadow now observes worker exit while
waiting for a grant or reply, including retirement before a record exists.
The change removes a private timeout dependency. The time until the kernel
reports exit and the owner runs still needs a deployment bound.
[Guard theorem and retirement controls](../proof/v3-oblivious-inference/README.md#when-the-local-request-guard-matters)

Retirement now cancels pending encoding once the owner observes worker
exit. Before successful mailbox publication this forces an empty slot.
After publication it preserves the original owner-state evolution, including
registration of a previously queued reply. The owner proof verifies both
cases over arbitrary subsequent modeled events.

Private prompt preparation also imposes an earlier ordering requirement.
While genuine stdin is still pending the pinned genuine client cannot send
its application request. The mailbox cover can send its fixed transport
prompt and receive a receipt in the same circumstance. A bound on the
eventual number of input bytes does not limit how long the input writer
may delay EOF. A full proof for that input interface must account for this
difference before using later grant or receipt evidence.
[Retirement proof and prompt ordering](../proof/v3-oblivious-inference/README.md#retirement-during-private-prompt-preparation)

The prepared-mailbox client now gates its cover request on the private
prompt outcome after authentication. The owner retains the accepted
envelope for the addressed worker until the local request cue and public
host grant. A signed-service run held private input pending for three
seconds, then accepted `Привет!` and delivered `Прив`. A second run rejected
invalid UTF-8 and closed after the four handshake frames. This closes
the request-presence discrepancy during a pending or rejected prompt in
this profile. Actual preparation and forwarding times, host stops and the
joint distribution of the rest of the view still leave the full application
advantage upper bound at 1.
[Prepared-client checks, theorem and replays](../proof/v3-oblivious-inference/README.md#cover-request-gated-by-private-prompt-preparation)

For equal completed private input bytes, the genuine client and prepared
mailbox now have a verified common acceptance rule. On acceptance their
1,052-byte private request envelopes agree byte for byte, including unused
token slots. With the dedicated epoch endpoints, this binds every modeled
worker evaluation to the genuine client's plaintext at every finite stop.
The proof still requires a comparison of input read completion, failures,
and other host-visible events across executions. The full application
advantage upper bound remains 1.
[Preparation decision and worker-input proof](../proof/v3-oblivious-inference/README.md#equality-of-the-private-preparation-decision-and-worker-input)

For the prepared mailbox profile, independent legal short reads of the
same ordered stream now give identical completed input bytes. The private
helper uses the genuine client's unbuffered input reader. In paired
overflow runs each client left exactly 959 of 1,024 bytes in the pipe and
closed its transport after authentication. This removes an observable
read-ahead difference on oversized input and the need to match ordinary
read chunk sizes for the completed payload claim. Which reads have
returned at a given host stop, their errors, and the timing of later
processing still require deployment evidence.
[Short-read proof and paired replay](../proof/v3-oblivious-inference/README.md#private-input-consumption-across-short-reads)

For the stopped view, the prompt proof now gives the exact increase in
distinguishing advantage from observing a truthful prompt report, given
finite rational joint execution laws. For invalid input and matched public
history masses, only the difference in already-visible rejection mass at
each history contributes. The deployment-wide upper bound remains 1.
[Stopped-report calculation](../proof/v3-oblivious-inference/README.md#prompt-reports-at-an-observer-selected-stop)

The prepared owner's private reply and the public relay's EOF are distinct
observations. A fresh paired overflow capture preloaded both input pipes
before startup. Each relay observed four handshake frames followed by EOF,
about one second after forwarding the final frame. The two EOF intervals
differed by 52,426 ns. This measures one pair under the same input
availability rule. Earlier handshake timing and other host-visible effects
remain in the full application comparison.
[Observer scope and signed replay](../proof/v3-oblivious-inference/README.md#relay-observation-with-overflow-input-ready-before-startup)

For both pinned clients the native checker now traces the successful
one-second absolute wait through the branch that inspects a rejected
prompt. It establishes a lower bound on normal rejection propagation.
Two traced overflow runs bind the actual client targets to the observed
EOFs. The remaining deployment terms include the authentication-dependent
target, post-target latency, and competing failure or stop paths.
[Native gate and syscall replay](../proof/v3-oblivious-inference/README.md#client-deadline-on-prompt-rejection)

The overflow rejection comparison now also covers a genuine client with
its Qwen worker reserved before authentication, as on the prepared cover
side. A paired replay confirmed that both reservations survived through
public retirement without a positive grant. Both offers arrived about
53 ms after the corresponding challenge forward, while a later handshake
interval measured 41.13 ms on cover and 1.26 ms on genuine. The capture
closes a startup mismatch in the rejection fixture. It supplies no
worst-case bound on host-visible timing.
[Reserved rejection comparison](../proof/v3-oblivious-inference/README.md#overflow-rejection-with-both-workers-reserved-before-authentication)

A shared dispatcher client now uses one pinned ELF for both experiments.
Its native gate authenticates the service and arms the prompt release
clock before consulting the trusted role setting. This removes the need
to compare two separately compiled handshake implementations in this
profile. Relay-visible timing and failures during that common code still
depend on the environment and remain part of the stopped-view obligation.
[Shared executable and replay](../proof/v3-oblivious-inference/README.md#one-client-executable-through-authentication)

The shared binary also completed an accepted addressed Qwen epoch in
each role. Both clients delivered `Прив` on private input `Привет!` and
published readiness 1. The native checker binds their post-selection
waits to the common pre-selection target. The accepted fixtures exercised
different input schedules, and these results do not supply the joint
deployment law. [Native checks and accepted replays](../proof/v3-oblivious-inference/README.md#one-client-executable-through-authentication)

The shared cover client's request checkpoint now has a native proof of
positive private preparation. With the owner's positive decision excluded,
the checkpoint is unreachable even through the compiler's shared error
paths. The local admission cue also requires completion of the client's
request-frame writes. Host grant acceptance, relay observation and worker
wake timing remain deployment obligations.
[Shared cover admission proof](../proof/v3-oblivious-inference/README.md#shared-cover-admission-after-private-preparation)

The shared dispatcher binary now has native checks from the 50-byte
response read through the matching 36-byte receipt write and local cutoff
ticket. A positive cover latch requires both a local ticket and the owner's
positive reply. The genuine latch uses the local qualifying response.
The strict worker-clock cutoff, partial I/O, and fixed-record eligibility
are checked. Timing of the kernel, relay and actual notification remains
in the application bound. [Shared receipt proof](../proof/v3-oblivious-inference/README.md#shared-response-receipt-at-the-cutoff)

The shared client now has a native check for the public dispatch opportunity
100 ms after cutoff. Each role requires successful timer setup before
entering its thread scope. Both dispatch callbacks implement the same
guarded single-send rule. Equal host-visible send times or failure
probabilities still require a deployment argument. The full application
advantage upper bound remains 1.
[Shared timer and dispatch proof](../proof/v3-oblivious-inference/README.md#shared-dispatcher-timer-and-send)

In the mailbox collector the EOF observation now arms retirement before
relay socket shutdown or frame-log close. The same public timer can issue
the cleanup command while shutdown is stalled or after shutdown fails.
The command issue time still depends on OS scheduling, and acceptance and
actual worker exit remain separate observations.
[Retirement implementation and controls](../proof/v3-oblivious-inference/README.md#mailbox-retirement-during-relay-shutdown)

The mailbox simulator can now take its cleanup trigger directly from the
collector's public observation that the one-byte retirement pipe write
succeeded. Replaying two new signed rejection epochs verifies that both
roles reached that event. Its timing and the worker's later exit observation
still need a joint bound across roles and host stops.
[Retirement return and measurements](../proof/v3-oblivious-inference/README.md#public-return-of-the-mailbox-retirement-write)

The enrolled mailbox collector now follows its observed retirement request
return with a fixed confirmation byte. Both supervisors require confirmation
before issuing the normal kill. Verus proves that the simulator already has
its trigger at the preceding prefix. Early receipt of the request alone
can no longer cause normal teardown. A failed channel can still force cleanup,
and timing of confirmation and actual exit remains in the host view.
[Confirmation protocol, proof and signed epochs](../proof/v3-oblivious-inference/README.md#supervisor-confirmation-after-the-public-retirement-return)

Both shared mailbox roles exercised strict two-byte retirement after a
successful Qwen answer. Verus verifies the strict receiver for arbitrary
finite control bytes. In the genuine accepted epoch a live affinity sample
found that the worker and relay could run on the same 62 logical CPUs.
The older disjoint-core placement proof therefore does not cover this
fixture. Resource contention and the joint stopped timing law remain open.
[Accepted runs, replay and affinity evidence](../proof/v3-oblivious-inference/README.md#confirmed-retirement-after-an-accepted-qwen-request)

A mailbox placement profile now excludes both hardware threads of the
reserved worker core from the relay and collector. Two accepted epochs
used the same preloaded private prompt, returned the same genuine answer,
and confirmed retirement. Two rejection epochs exercised the same placement.
Verus proves the CPU eligibility property at every modeled prefix under
mask inheritance, fixed topology and no crossing affinity reassignment.
On this host all 60 relay CPUs still share the worker's last-level cache
and NUMA node. Shared memory-system effects, other host activity and joint
timing under adaptive stops remain unbounded. The full advantage upper
bound remains 1. [Placement proof and accepted runs](../proof/v3-oblivious-inference/README.md#accepted-request-with-matched-input-availability-and-separate-cores)

The shared profile retains the host's public grant, delay or stop choice.
Coupling the host's policy and random tape at an identical public history
adds zero advantage for the choice itself. A real pipe control exercises
a stop after kernel delivery but before the writer records acceptance.
The simulator sees the pending grant at that point. The enrolled worker
can also lock its main stack to a public 512 KiB extent before readiness.
For a live worker under the checked reservation and the modeled Linux
growth rule, that extent is constant. Both new accepted runs confirmed
the size, and both delivered the genuine Qwen answer. Grant timing,
worker faults and exit, shared memory traffic and the rest of the stopped
host view still lack a joint deployment bound. The unconditional upper
bound remains 1.
[Grant prefix](../proof/v3-oblivious-inference/README.md#public-grant-while-the-issuer-is-descheduled) · [Stack proof and accepted runs](../proof/v3-oblivious-inference/README.md#fixed-main-stack-reservation-before-mailbox-admission)

After local confirmation both mailbox supervisors now issue one normal
signal to the reserved worker's process handle. The proof matches this
issue count at every matched command and dispatch prefix, including stops
while a return is pending. Two traced, signed rejection epochs verified
the issuer and target and observed the later wait status. The supervisor
wait timestamp is private. Matching the public command alone still leaves
actual exit, signal timing, and resource release in the deployment bound.
[Process-handle retirement proof and traces](../proof/v3-oblivious-inference/README.md#confirmed-retirement-through-the-reserved-workers-pidfd)

Premature loss of the retirement channel now leads to a targeted pidfd
signal in both mailbox supervisors. The stopped-prefix proof covers the
first attempt on either authorization or channel failure. A failure before
confirmation stays terminal, so later scheduling cannot convert emergency
cleanup into an authorized command. Kernel errors, recovery and timing
still require a deployment bound.
[Channel-loss proof and controls](../proof/v3-oblivious-inference/README.md#worker-signal-when-the-retirement-channel-closes-early)

The retirement proof now characterizes entry into best-effort recovery
after a failed pidfd signal at any host stop. If recovery also fails,
the supervisor propagates both errors and records no successful wait.
Error probabilities, dispatch times and effects of the fallback process
poll still need a deployment law.
[Stopped recovery proof and controls](../proof/v3-oblivious-inference/README.md#recovery-after-a-failed-worker-signal)

For the capped mailbox worker, the native arithmetic check excludes
unmasked SSE floating-point exceptions as an input-dependent stop,
assuming the x86 execution and OS state-preservation contract. The
service has two checked floating-point gates before protocol entry,
and the pinned mailbox worker has no decoded instruction that loads
MXCSR. Hardware operand latency and the joint host timing law still
require bounds. [Floating-point controls and fixture](../proof/v3-oblivious-inference/README.md#floating-point-controls-in-the-capped-mailbox-worker)

The capped Qwen worker now has a direct native check for both hardware
integer divide sites in its inference symbols. At the enrolled BF16 shape,
one site is unreachable and the other receives only the public scan index
and public width. A stateful operand-cost proof gives zero incremental
divide-cost difference at equal instruction counts under its common-state
premise. Hardware contention, unequal progress at host stops, and the full
application bound remain open.
[Native operands and stopped costs](../proof/v3-oblivious-inference/README.md#integer-division-operands-in-the-capped-mailbox-worker)

For prompts of up to 64 bytes, the shared tokenizer uses 261 slots. Verus
now proves that successful normalization suffices for the encoder to return
at most 261 token IDs. This removes post-normalization tokenization failures
from the admission proof. The admission theorem below establishes total normalization on the bounded
template.
[Tokenization after a successful normalization](../proof/v3-oblivious-inference/README.md#tokenization-after-a-successful-normalization)

The V3 proof now carries a decomposed sequence's UTF-8 byte budget through
all Unicode composition steps, re-encoding and tokenization. It checks the
940 linked composition rows and covers the algorithmic Hangul cases. The decomposition proof bounds all intermediate scratch use as well. [Composition capacity proof](../proof/v3-oblivious-inference/README.md#utf-8-capacity-through-composition)

On the enrolled tables, every valid UTF-8 prompt of up to 64 bytes now
provably prepares a valid fixed-size request on ordinary return. The
bound covers every Unicode scalar and the fixed chat template. This closes
tokenizer rejection as a source of differing admission decisions for these
inputs. Host stops during reading or preparation and the joint timing of
publication and worker progress still require a deployment bound.
[Bounded admission theorem](../proof/v3-oblivious-inference/README.md#admission-for-every-valid-bounded-prompt)

For valid bounded input, the stopped-report proof now reduces the joint
probabilities needed for the prompt verdict to posted EOF acceptances and
posted read or helper failures. It permits different short reads and
different stops in each arm. A pinned-helper control confirmed that
delivering all 64 bytes while keeping the pipe open still withholds the
reply. Separate read and launch failures each prevented mailbox publication
after a positive grant. The full host bound still needs the joint stopped
laws for the enrolled deployment.
[Stopped bounded-input report calculation](../proof/v3-oblivious-inference/README.md#stopped-prompt-reports-on-bounded-valid-input)

The private prompt tokenizer in the shared genuine client and the cover
helper has matching native instruction sequences across ten inference
functions, including their references to the ten enrolled tables. Their
table addresses differ. During the first template-character lookup, six
searched keys cross a 64-byte boundary in the genuine image and zero do
in the helper. Equal private inputs therefore do not imply equal cache-line
access patterns across these builds. The effect on public timing remains
unbounded. [Native preparation comparison](../proof/v3-oblivious-inference/README.md#native-private-prompt-preparation-in-both-roles)

The shared-client variant with page-aligned tokenizer tables removes the
six-versus-zero line-boundary discrepancy for the first template lookup.
More generally, equal table and byte-offset traces now have equal line and
page reuse for all ten tables, assuming page-aligned loading. Both rebuilt
binaries and the bounded preparation proof were checked. Cache state,
physical placement, other memory traffic and timing at host stops still
require a deployment law.
[Aligned tokenizer layout](../proof/v3-oblivious-inference/README.md#page-aligned-private-tokenizer-tables)

For a true-LRU cache and equal logical table-access traces, arbitrary initial
cache states can cause at most one set's associativity in hit/miss differences
per set. With 64 sets and 12 ways, this gives 768 across an uninterrupted
trace. Each disturbance of one set adds at most 12 to the bound on subsequent
matched accesses. Turning that count into a deployment timing bound still
requires a replacement policy, interference budget and timing law.
[Cache-state proof](../proof/v3-oblivious-inference/README.md#initial-cache-state-during-aligned-tokenization)

The page-aligned client has completed paired non-debug Nitro epochs.
Both roles accepted the preloaded private prompt `Привет!`, returned
`Прив`, and confirmed scheduled retirement. Native checks on the aligned
client bind successful authentication and the clock arm to the trusted
role lookup, and both role checkpoints to their successful absolute waits.
The observed request-to-response intervals differed by 64.814 microseconds
in this pair under default host scheduling. A worst-case stopped-host
timing law remains open.
[Aligned native gates and signed pair](../proof/v3-oblivious-inference/README.md#aligned-client-through-authentication-and-request-release)

The aligned tokenizer's conditional cache bound now feeds the actual
absolute-wait rule. If a cover-side observation shows more headroom than
the justified cross-arm preparation-time gap, preparation contributes zero
to the forwarding-time difference. The clock-arm offset and subsequent
wake, scheduling and transport delays remain. The proof also gives sharp
directional bounds when headroom covers only part of the gap.
[Cache cost through request release](../proof/v3-oblivious-inference/README.md#cache-cost-through-the-request-wait)

A second request-gate theorem can use bounds on marginal miss costs and
counts without assuming LRU replacement or equal access sequences. On
the trusted x86 host we collected non-multiplexed cycles, instructions
and Linux L1D read misses for 30 public-input helper invocations. These
observations quantify the measured workload. Applying the theorem to all
valid prompts at active host stops still needs certified upper costs and
a bound on the rest of preparation.
[Counter measurements and scope](../proof/v3-oblivious-inference/README.md#request-cost-from-miss-counters)

Two separately launched non-debug Nitro epochs measured the aligned
client's request wait and the public grant in the same execution.
Preparation finished with at least 999.025 ms remaining for the genuine
client and 994.788 ms for the cover. Both received the same immediate
grant choice. The simulator observed the issuer's recorded acceptance in
each epoch, 57.533 µs and 270.317 µs after the respective decisions.
Coupling the public choice removes the need to estimate the host's grant
probability. A full proof still needs the joint law of observable effects
through stops inside that interval, including kernel delivery, worker
wake, and shared-resource effects. The full advantage upper bound remains 1.
[Paired measurements and replay](../proof/v3-oblivious-inference/README.md#observed-headroom-before-the-public-request-grant)

On the aligned client, the genuine and cover workers use the same native
TCP frame writer. The cursor proof covers interruptions and short writes
through the 1,085-byte request. In loopback replays through the actual
collector, every incomplete prefix of each recorded request withheld the
public grant. A live stop with just the last byte missing also withheld
it until the byte arrived. This locates the earliest grant relative to
request progress. Timing and partial traffic on the incoming connection
remain observable before that point.
[Native checks and all-offset controls](../proof/v3-oblivious-inference/README.md#partial-tcp-requests-before-the-public-grant)

The contiguous-request profile submits the four-byte length and 1,081
ciphertext bytes in one write loop in both client roles. The verified
method emits only prefixes of the authenticated frame when I/O fails.
When the first write accepts the whole frame, the previous mandatory
stop between two client sends disappears. Host observation of partial
TCP delivery and the subsequent grant remains possible. This changes the
client's request schedule without adding a disclosure.
[Proof, native checks and scope](../proof/v3-oblivious-inference/README.md#sending-the-authenticated-request-in-one-contiguous-slice)

In two fresh non-debug Nitro epochs the contiguous request frame reached
the collector in one client send per role. Forwarding followed the public
request wait target by 1.966 ms for genuine and 3.640 ms for cover.
For an adaptive read that stops within the four-byte header, the verified
byte contribution is zero under a common receive driver. Observed
timestamps, ciphertext beyond that header, host stops during later
grants and shared hardware effects remain in the application comparison.
The unconditional advantage upper bound remains 1.
[Signed paired evidence](../proof/v3-oblivious-inference/README.md#contiguous-writes-observed-in-signed-nitro-epochs)

For adaptive request reads, the packet-game reduction now pays the
addressed ciphertext advantage once per epoch. If the host already sees
each returned byte count, a verified reader uses it at that event and
needs no extra request-presence disclosure. It issues zero ciphertext
queries through the four-byte header and at most one thereafter. On
matched public contexts and receive effects, only the single packet term
enters this projection. The joint law of those effects under host stops,
and the remaining application observations, still require deployment
bounds. The full unconditional upper bound remains 1.
[Reduction, assumptions and compiled controls](../proof/v3-oblivious-inference/README.md#one-packet-challenge-for-adaptive-request-reads)

For the contiguous client, the value of a stopped receipt adds zero
distinguishing advantage conditional on its public return counts and,
from byte five onward, the matching addressed response ciphertext already
being visible. Reconstruction preserves the observer's decisions at every
prefix, including stops during partial writes. The proof still needs the
joint deployment law for the remaining observations, including timing,
worker wake and exit, and shared-resource effects. The unconditional
application upper bound remains 1.
[Receipt proof and replay scope](../proof/v3-oblivious-inference/README.md#reconstructing-stopped-receipts-from-the-public-response)

The enrolled collector reads the entire addressed response before forwarding
any of it. For a simulator with the collector's public stream and an ordered,
byte-preserving client connection, the verified forwarding invariant gives
the matching ciphertext by the time the client can produce a receipt.
This discharges the response-availability premise for that observation
point, even if client consumption precedes the collector's send return.
The actual receipt count and event timing still enter the host comparison.
[Collector proof and stopped TCP controls](../proof/v3-oblivious-inference/README.md#response-availability-at-the-collector)

Inside trusted prompt preparation, two-byte inputs with identical lookup
counts can touch different pages. For `ß` and `Ω`, both aligned
executables visit different decomposition-table pages on the fourth of
eleven probes. Hence private page-trace equality across prompts cannot
justify a timing bound for this implementation. The host comparison
still needs a bound on whatever effects of those accesses cross the
trusted boundary. [Native witnesses and scope](../proof/v3-oblivious-inference/README.md#private-prompt-preparation-has-input-dependent-page-accesses)

A new optional contiguous-client build gives Unicode decomposition a
fixed address schedule per scalar. Both linked kernels sweep all 49,440
table bytes and retrieve the result without a private-index load.
Exhaustive scalar comparison checked active output equivalence, and ten
end-to-end encoder controls matched their previous request bytes. The
number of scalar calls and the rest of normalization and BPE remain
input-dependent. A full stopped-host claim still requires their observable
effects, the runtime timing law and enrollment of the new binaries.
[Candidate scope and checks](../proof/v3-oblivious-inference/README.md#fixed-address-decomposition-in-the-candidate-client)

The padded decomposition candidate removes scalar count from the table
sweep for a bounded request. The compiled client and helper each scan
all 2,060 rows for all 133 public slots. This fixes the sweep at
6,575,520 logical table bytes per prepared request reaching batch
completion. Given correct scalar results, the active-prefix proof
preserves the reference ordering and scratch errors. UTF-8 packing and
subsequent tokenizer phases still depend on the prompt. Stops may reach
different instructions at the same host time. The full unconditional
advantage upper bound remains 1.
[Scope, native checks and controls](../proof/v3-oblivious-inference/README.md#fixed-count-of-decomposition-sweeps-for-bounded-prompts)

The byte-position client candidate also fixes the relative memory addresses
of scalar packing once the padded input buffer is available. It visits
all 133 byte positions and writes a scalar or an inactive sentinel at each
position. Verus checks reconstruction for every valid UTF-8 prefix, and the
two rebuilt packers use a public loop bound. The initial copy into the
guarded buffer still uses the private input length. Post-sweep ordering,
later tokenizer phases and deployment timing remain open.
[Byte-position proof and native scope](../proof/v3-oblivious-inference/README.md#packing-utf-8-into-public-byte-positions)

The borrowed-template candidate removes the used-length copy before
byte-position packing. The formatter and packer share a single 136-byte
allocation, and the formatter has a 133-byte writable prefix. Verus
connects prefix validation and the fixed-window decoder to the reference
formatted text. Both rebuilt binaries pass the same buffer base along the
V3 path. The formatter itself and the UTF-8 validator still use the private
length. The unconditional application advantage bound remains 1.
[Borrowed-buffer proof and checks](../proof/v3-oblivious-inference/README.md#borrowing-the-formatted-template-for-byte-position-packing)

The formatted-input candidate removes a second private-length UTF-8 pass
between chat formatting and byte-position packing. Verus establishes
the formatted prefix from the typed prompt and public literals. The
verification executable checks the two literal premises. Both candidate
binaries pass the typed buffer to the guarded encoder after fixed-size
scratch initialization. Initial admission, formatting, post-decomposition
work and host-visible scheduling and timing still require coverage.
[Constructor theorem and native scope](../proof/v3-oblivious-inference/README.md#utf-8-validity-from-the-template-constructor)

The fixed-suffix candidate eliminates the private destination address for
the 52-byte chat suffix. Both compiled clients visit all 65 possible
offsets and use the private length only to select the replacement bytes.
Verus checks the resulting template against the reference for every
admitted length. The preceding user-byte copy still has private length,
and the fixed sweep gives no elapsed-time bound for a stopped host.
[Proof, native schedule and controls](../proof/v3-oblivious-inference/README.md#fixed-address-placement-of-the-chat-suffix)

The direct-input candidate removes the private-length copy of user bytes
inside formatting. Both readers place the bytes into their final template
allocation, retaining the 65th-byte overflow probe. Verus connects
bounded EOF and in-place validation to the exact received sequence.
The initial read and UTF-8 validation, later ordering and tokenization,
and elapsed time under host stops still need coverage. The unconditional
application advantage upper bound remains 1.
[Direct-input proof and controls](../proof/v3-oblivious-inference/README.md#reading-the-prompt-into-the-final-template-allocation)

For bounded EOF, the optional fixed UTF-8 validator checks all 64
positions before branching on validity. Verus proves the verdict for
every bounded input. Both pinned local binaries use the same loop
instruction and relative address sequence across inputs. This closes the
validation-loop comparison at equal progress. Input arrival, subsequent
tokenization, the verdict path and elapsed time under adaptive host stops
remain in the application comparison. The unconditional advantage upper
bound remains 1.
[Fixed-address validation proof and controls](../proof/v3-oblivious-inference/README.md#fixed-address-validation-of-bounded-utf-8)

The optional combining-class scan removes the scalar-dependent choice of
table addresses within each lookup during normalization. Every call visits
the same 810 rows. The semantic proof covers every key, and the local
binary checks cover the traversal in the client and encoder. Lookup count,
character moves, later tokenization and wall-clock behavior still depend on
the surrounding execution. The full application advantage upper bound
remains 1.
[Combining-class proof and controls](../proof/v3-oblivious-inference/README.md#fixed-address-combining-class-lookup)

In the fixed-order candidate, the formatted client performs 532
combining-class lookups during canonical ordering and two 165-record
sweeps after each lookup. The verified insertion rule and fixed native
addresses cover stable ordering even for private sequences of combining
marks. Subsequent composition still takes a private number of steps and
uses private indices. End-to-end timing, tokenization and host-visible
resource effects remain open. The unconditional advantage bound remains 1.
[Canonical ordering proof and controls](../proof/v3-oblivious-inference/README.md#fixed-address-canonical-ordering-of-the-formatted-prompt)

The fixed-composition candidate removes the private trip count and
starter-address lookup in canonical composition. Each admitted formatted
prompt runs 165 rounds, including a full pair-table traversal and a
165-position destination sweep in every round. Verus proves equality
with the tokenizer composition model, and both local binaries exhibit
the fixed schedule at equal progress. Encoding the resulting scalars as
UTF-8, later tokenization and host-visible timing and resource effects
remain open. The unconditional application advantage bound remains 1.
[Composition proof and native controls](../proof/v3-oblivious-inference/README.md#fixed-address-canonical-composition-of-the-ordered-prompt)

The fixed normalized-byte candidate emits UTF-8 with 165 character reads
and 165 full sweeps of the 261-byte destination. The output and first
error agree with the tokenizer model, including malformed scalar inputs
and capacity exhaustion. Both pinned binaries exhibit the fixed loop
schedule. Downstream string validation, tokenization, observable timing
and shared resource effects remain in the comparison. The unconditional
application advantage upper bound remains 1.
[Normalized-byte proof and native controls](../proof/v3-oblivious-inference/README.md#fixed-address-emission-of-normalized-utf-8)

The optional byte-tokenizer candidate removes the normalized-prefix
validation pass from the enrolled formatted client. The emitter's
verified UTF-8 postcondition establishes the borrowed byte view, and the
token driver returns the original model's token IDs or error. In both
linked binaries the successful handoff reads zero normalized payload
bytes. Subsequent segmentation, category search, BPE, and host-observable
timing and resource effects remain open. The unconditional application
advantage upper bound remains 1.
[Byte-view proof and controls](../proof/v3-oblivious-inference/README.md#tokenizing-the-verified-normalized-byte-prefix-directly)

The category-cache candidate classifies every normalized byte position
before tokenization. In both pinned binaries, the number of Unicode
range lookups and the addresses they visit are independent of the
private text. Verus checks that the token driver consumes the correct
cached values on each substring. The driver's subsequent cache reads
and control flow still depend on segmentation. Added-token matching,
BPE, transport timing and host-visible resource effects remain in the
application comparison. The unconditional advantage upper bound remains 1.
[Category precomputation proof and controls](../proof/v3-oblivious-inference/README.md#precomputing-scalar-and-category-records-at-every-normalized-byte-position)

The bounded `--fixed-piece` client and encoder visit all 261 cached
positions seven times per plain-piece length calculation. Verus proves
the returned boundary agrees with the Qwen rule for every valid nonempty
substring. This accounts for the cache traversal within one invocation.
The number of invocations, added-token recognition, BPE, and observable
execution timing and resource effects still require a joint bound. The
public grant and readiness disclosures are unchanged. The unconditional
full-application advantage upper bound remains 1.
[Per-piece proof and binary checks](../proof/v3-oblivious-inference/README.md#fixed-cache-traversal-for-one-qwen-piece)

The bounded `--fixed-added` profile removes early mismatch and early success
from one added-token lookup. Every lookup aligns the private offset with nine
fixed passes and checks the entire public added-token vocabulary. Verus proves
the ID and length against the tokenizer model. The outer search still reacts
to private positions, including the locations of opening angle brackets. Its
call count, subsequent BPE work, and host-visible timing and resource effects
keep the unconditional full-application advantage bound at 1.
[Added-token proof and binary checks](../proof/v3-oblivious-inference/README.md#fixed-traversal-for-one-added-token-lookup)

For `--added-positions`, every successfully normalized bounded record now
executes 261 added-token lookups at the same positions, including padding.
Each later marker query reads the entire table. Verus establishes both the
current token and the next plain boundary for every reachable outer cursor.
The number of those cursor steps and the plain-piece and BPE work still
depend on the input. Their joint observable execution law, including timing
and shared resource effects, remains open. The unconditional application
advantage upper bound is 1.
[All-position recognition and its checks](../proof/v3-oblivious-inference/README.md#added-token-recognition-at-all-byte-positions)

In the bounded `--segment-schedule` profile, successful normalization leads
to one reverse pass that computes all next added-token boundaries, followed
by a forward read of every outer position. Ordinary tokenizer errors now
consume the remaining scheduled entries before returning. Verus proves the
token IDs, plain boundaries and ordinary error result agree with the
original model. This accounts for the ordered schedule-table reads. Private
work between reads still includes plain-piece segmentation, BPE and output
writes. The full host-visible execution and its timing remain open, with an
unconditional application advantage upper bound of 1.
[Outer schedule proof and checks](../proof/v3-oblivious-inference/README.md#public-scan-of-outer-tokenizer-positions)

In the bounded `--bpe-tables` profile, a scratch-admitted plain piece of
(n>0) bytes runs exactly (n-1) BPE reduction rounds, including masked rounds
after the last real merge. Every adjacent-pair lookup traverses the same
151,387 merge records. The real merge positions and number of successful
merges no longer determine which table records are read or the number of
rounds for that piece. The caller still chooses the piece boundaries, output
offsets and capacities. In particular, 64 identical ASCII letters and 64
identical digits took different times through the local request encoder.
The joint host-visible execution law remains open and the unconditional
full-application advantage upper bound remains 1.
[Per-piece theorem, native checks and timings](../proof/v3-oblivious-inference/README.md#padded-bpe-rounds-within-a-plain-piece)

The bounded `--record-bpe` profile fixes the completed record's BPE table
accesses across piece boundaries. Once composed scalars enter the bounded
encoder, it performs 261 byte-token scans, 260 initial adjacent-pair lookups and 260 reduction
rounds with two lookups each. A byte-emission overflow uses an empty
logical view and preserves the original error. Ordinary tokenizer errors
spend the remaining rounds through the same native code. For an observation
consisting solely of the ordered relative BPE-table addresses through
ordinary completion, a simulator can emit the 261 public byte scans followed
by the public merge-tree traversal repeated 780 times. This gives identical
traces and distinguishing advantage zero for that projection. For a stop
inside the encoder that reveals only a prefix of those addresses, the
statistical distance equals the distance between the two laws of the number
of observed addresses. The count determines the prefix and can be recovered
from its length. Instructions, workspace accesses and clock times can differ
between table reads. The unconditional full-application advantage upper bound remains 1.
[Record-wide workload, verification and measured cost](../proof/v3-oblivious-inference/README.md#record-wide-bpe-table-workload)

For the enrolled formatted path, a valid UTF-8 prompt of at most 64 bytes
always fits the 165-scalar ordering buffer. This includes prompts that fill
the buffer exactly. The verified decomposition bound now supplies the
capacity premise for the 532-candidate ordering fold. The pinned native
client and helper send the successful ordering result through composition
to the record-wide BPE schedule. Thus an earlier ordering overflow cannot
distinguish two such prompts. The zero-advantage claim concerns completed
relative BPE-table addresses for valid inputs. At the local reader,
a rejected one-byte malformed input has an empty BPE trace, giving distance
1 against a completed valid one-byte input for this projection. Private
workspace reads and timed or interrupted observations also remain open.
[Bound, assumptions and controls](../proof/v3-oblivious-inference/README.md#reaching-the-bpe-schedule-from-a-bounded-formatted-prompt)

With `--pad-rejections`, every completed local EOF read of at most 64 bytes
runs the same record-wide BPE table schedule, including malformed UTF-8.
Invalid input uses a local empty prompt and returns rejection with every
token ID zeroed. For the completed relative BPE-table address projection
the valid-versus-malformed distance falls from 1 to 0. A cover client also
encodes its public prompt while the owner prepares the private input and
requires acceptance before sending a request. Private workspace accesses,
timed stops, read failures and the joint observer history remain open.
[Bounded rejection theorem and measurements](../proof/v3-oblivious-inference/README.md#padded-rejection-at-the-bounded-reader)

The enrolled client and helper exercised this change in two non-debug
Nitro epochs with a one-byte malformed input. The observer verified both
signed offers and saw EOF after the handshake without an application
request. Last-handshake-frame to EOF took 1,000.562 ms for cover and
1,000.612 ms for genuine. These are individual observations. The
unconditional full-application advantage upper bound remains 1.
[Paired capture and replay](../proof/v3-oblivious-inference/README.md#padded-rejection-at-the-bounded-reader)

The bounded padded-rejection profile keeps the host's existing grant
decision. The genuine reservation's public Qwen request can be constructed
before worker startup. A checked recognizer and both enrolled native
encoders agree on its entire 1,052-byte envelope. Consequently genuine
admission no longer waits for an encoder after the grant. Publication is
still a separate kernel operation. In a full-queue control the owner
received the positive grant, observed a send error and published no worker
request. The host's choice at a matched public history adds zero advantage.
The joint timing and failure law after that choice remains open.
[Prepared grant path and controls](../proof/v3-oblivious-inference/README.md#preparing-the-genuine-reservations-public-request-before-the-grant)

A paired non-debug Nitro capture with the prepared request delivered
`Прив` for `Привет!` in both roles. From the local owner's grant read to
its mailbox send return, the two samples were 110.819 µs for cover and
99.005 µs for genuine. The unconditional full-view upper bound remains 1.
[Capture, timing definitions and replay](../proof/v3-oblivious-inference/README.md#preparing-the-genuine-reservations-public-request-before-the-grant)

The bounded padded-rejection profile now also accounts for the scratch
and neighbor-cache addresses used inside its 260 BPE merge rounds. Both
enrolled binaries perform the same 676,780 word accesses, with fixed
relative addresses and read/write directions. At an arbitrary stop the
prefix can be reconstructed from the number of completed accesses. The
prefix length recovers that count, so this substitution preserves exactly
the joint distinguishing advantage with any other host observations.
Bounding the count reached by a wall-clock stop, accesses outside the
rounds and physical resource effects remains necessary. The unconditional
full-application upper bound is still 1.
[Workspace schedule and stopped-prefix theorem](../proof/v3-oblivious-inference/README.md#scratch-and-neighbor-cache-addresses-inside-the-bpe-merge-rounds)

The bounded encoder's initial row preparation contributes 1,564 fixed
relative workspace accesses. In the subsequent BPE initialization loop,
the scratch and cache destinations restart at zero for each plain piece.
Verus proves that the completed relative address sequence identifies
exactly the lengths of the nonempty pieces initialized. At a stop it
identifies each piece-local index whose scratch store has executed.
Equal input length or equal gather count cannot discharge this obligation
for an observer who sees the destinations. The deployment still needs
to hide or bound their effects, or use an input-independent write schedule.
[Native evidence and stopped-trace theorem](../proof/v3-oblivious-inference/README.md#workspace-addresses-during-bpe-initialization)

The fixed-initialization client removes the piece-boundary information
previously present in its initialization destinations. Each byte sweeps
every scratch word and cache entry, and a record-wide budget pads the
number of byte calls to 261. For a completed bounded read the resulting
410,290 relative workspace accesses have distance zero across inputs.
At a stopped prefix only the number of completed accesses is needed to
reconstruct this projection. The interleaving with merge rounds and
output operations can still depend on the input. The full-application
advantage upper bound remains 1.
[Implementation, proof and reproducible checks](../proof/v3-oblivious-inference/README.md#fixed-initialization-writes-across-all-bpe-pieces)

Four signed Nitro epochs exercised the fixed-initialization binaries.
Both roles delivered the genuine two-token answer for the bounded valid
prompt. Both rejected the malformed byte before sending an application
request. The accepted signed offers differed by one byte in length.
These captures exercise the application path and leave the joint law of
host observations open.
[Captured evidence and replay](../proof/v3-oblivious-inference/README.md#fixed-initialization-writes-across-all-bpe-pieces)

For the paired BPE profile, initialization and merge rounds now have a
public joint order. On every completed bounded tokenizer read, the two
audited client-side binaries run 521 pairs. Each pair calls initialization
then merge, including padding after errors. The labeled sequence of
2,173,613 relative workspace accesses has distinguishing advantage zero.
At an adaptive stop the simulator can reproduce this projection given the
number of accesses reached. The distribution of that count at a host-chosen
time, accesses made by the surrounding code, and the full stopped host
transcript remain open. The unconditional application bound is still 1.
[Paired tokenizer proof and native checks](../proof/v3-oblivious-inference/README.md#paired-bpe-initialization-and-merge)

The native audit attributes exactly 19,540,695,037 architectural
instructions to preparation and the 521 paired BPE calls on a completed
read in either pinned binary. Across four local measurements per input,
the whole encoder retired about 6.4 million more user instructions for
64 ASCII digits than for 64 ASCII letters. Consequently the evidence
supports a fixed count only for the audited routines. Any use of a
whole-process counter in the host model still needs its own argument.
[Counts, raw observations and scope](../proof/v3-oblivious-inference/README.md#paired-bpe-initialization-and-merge)

Four signed Nitro captures exercise the paired tokenizer and the existing
public-grant authorization rule. The valid prompt produced the same two-token
Qwen answer and notification in both roles. Malformed input reached EOF
without a request, grant or notification in both roles. The two valid
runs used the same grant policy and had different observed grant-return
and worker-exit times. Reusing the host choice resolves its contribution
at common history. A deployment bound still needs the joint law of the
observed effects through a host-selected stop.
[Captures, intervals and replay](../proof/v3-oblivious-inference/README.md#paired-bpe-initialization-and-merge)

A record-wide piece budget now forces every completed composed encoding to
make 261 calls to the same piece-length routine. In the two pinned binaries
this fixes 476,847 row visits and 25,576,434 architectural instructions in
those calls. On the same 64-letter and 64-digit inputs, the whole encoder's
measured instruction difference fell from about 6.40 million to about
230 thousand. Its absolute instruction cost increased. The surrounding
code and the joint observations available at host-chosen stops still
leave the full application advantage upper bound at 1.
[Verification and measurements](../proof/v3-oblivious-inference/README.md#record-wide-budget-for-piece-traversal)

At the enrolled 261-word capacities, bounded BPE and added-token output
now use the same fixed transfer as record padding. Its compiled code
visits both complete arrays on every call. The whole-encoder instruction
difference between the measured 64-letter and 64-digit inputs fell to
3,817–4,612. The output-array projection has zero advantage at matched
progress. Actual progress at a host-selected time, interleaving between
kernels and the other host observations still lack a joint deployment
bound. The unconditional application upper bound remains 1.
[Fixed-output proof and native measurements](../proof/v3-oblivious-inference/README.md#fixed-output-addresses-for-token-copies)

A separate fixed-size reducer now proves and executes 260 global merge
rounds for all the supplied pieces together. With correct piece boundaries
and at most 261 starting tokens it returns the exact independent Qwen
reductions, preserving piece order, ties, literal singletons and padding.
Its cache needs 781 whole merge-table lookups, including idle work.
Integration with the segmenter and the deployed request path remains open.
[Record reducer, proof and controls](../proof/v3-oblivious-inference/README.md#a-single-merge-schedule-across-piece-boundaries)

The integrated record-wide client now constructs that partition from the
actual segmenter. Verus checks the exact output words for the bounded request.
At matched entry layout and instruction progress the compiled global reducer
has equal instruction and data-address prefixes, covering 12,306,838,201
instructions per ordinary completion. This closes the per-piece BPE
interleaving inside reduction. Preparation can still reach the reducer at
different times and interleave earlier packing operations differently.
The joint stopped host and recipient law remains open, so the unconditional
full-application advantage upper bound remains 1.
[Integrated proof, native audit and observations](../proof/v3-oblivious-inference/README.md#record-wide-reduction-in-the-request-client)

The ordered-packing variant also closes the interleaving of the three
packing kernels. Its erased cursor verifies exactly 261 ordered triples
of a schedule read, a piece scan and a store. The row index is public,
including during literal continuations and padding. This removes piece
boundaries from the sequence of those events. It leaves instruction
paths between events and progress at host-selected times in the residual.
[One packing cycle per physical byte](../proof/v3-oblivious-inference/README.md#one-packing-cycle-per-physical-byte)

For the audited record reducer there is a lossless reduction at arbitrary
stops. In the structural view that observes retired rows and entry layout,
replacing each uninterrupted sequence of reducer rows by its length
preserves the optimal distinguishing advantage, even with different
progress in the two arms. All interleaved host and addressed observations,
including their times, stay in the view. The remaining deployment question
is the joint law of those counts and observations. Grant, delay and stop
remain the host's public choices. Kernel acceptance, actual wake, retirement
and partial I/O are among the outcomes whose law still matters.
[Stopped-view proof](../proof/v3-oblivious-inference/record_stopped_view.rs)

### Fixed two-slot entry to private reply detokenization

In the revised development client, every complete 16-byte reply that reaches
text decoding takes the same architectural path through validation and into
the tokenizer. This includes a malformed tag, a refused request, first-token
EOS, and two genuine tokens. The parser masks refused records and substitutes
a skipped special token for each absent slot. Verus proves that the change
preserves every accepted text and tokenizer error at any output capacity.
A genuine empty answer and refusal still have distinct private results.
[Wire parser and text contract](../src/v3_wire.rs) · [Addressed text proof](../proof/v3-oblivious-inference/sealed_reader.rs)

The x86-64 replay checks the 99 instructions in the parser and its enclosing
preparation function in the local private-record executable and the staged
checkpoint client. The count excludes the callees that process the slots.
Given common entry layout, valid buffers, a common return address and ordinary
execution, each instruction prefix has the same control flow and data
addresses. The tokenizer receives exactly two slots and the same skip-special
flag. Replay rejects a binary mutation changing the slot count to one.
To repeat the local check, build the release example with
`cargo build --release --features v3-oblivious --example v3_private_record`
and pass the resulting executable to
`python3 proof/v3-oblivious-inference/check_reply_parser.py`.

Separate checks below cover the tokenizer callees. Wall-clock progress and
delivery probabilities still require deployment evidence.
The signed fixed-record epoch below exercises the static client. The joint
stopped host and recipient observations remain open, and the unconditional
application advantage upper bound remains 1.
[Native replay](../proof/v3-oblivious-inference/check_reply_parser.py)

### Fixed-address reply vocabulary lookup

The private-record executable and the staged checkpoint client now resolve both
physical token slots before processing either token's text. For each slot the
lookup scans the offset table and all 976,309 vocabulary bytes, including for
a skipped special token or an invalid ID. Each of the 128 residue classes can
hold at most one selected byte. A second scan over those 128 scratch slots for
each output position puts the bytes back in token order. The linked offset
table establishes a maximum token width of 128, so no valid ID takes the
wide-token fallback. Invalid IDs select an empty range before gathering.
Verus proves exact correspondence with the ordinary tokenizer lookup,
including invalid IDs, and verifies the two prepared lookups against the
existing text decoder contract. [Lookup](../src/tokenizer_tables.rs) ·
[Text decoder](../src/tokenizer_decode.rs)

The native check follows the fixed two-slot call through the handoff of both
prepared token descriptors to the decoder. It binds both linked tables to their source bytes and checks
the instruction blocks, branch targets and RIP-relative table addresses in
both local release executables. At common entry layout and architectural
progress, the lookup instructions and data addresses through the handoff
are independent of the 16-byte reply. Changing the byte-scan stride from
128 to 64 fails replay. Run
`python3 proof/v3-oblivious-inference/check_reply_lookup.py BINARY`.
Each descriptor carries a storage address, physical and logical lengths, and
a validity flag. The decoder can observe validity after the handoff. Wall-clock progress,
cleanup and the joint law of host observations and private deliveries at
adaptive stops remain open. [Native lookup replay](../proof/v3-oblivious-inference/check_reply_lookup.py)

### UTF-8 repair on both 128-byte token buffers

On the pinned vocabulary, each prepared token has a 128-byte physical buffer.
The decoder runs one transition per position and masks the result beyond the
logical length. A skipped special token has logical length zero. On invalid
IDs or an output-capacity failure, the same loop consumes all remaining
positions and retains the original error. Software-counter tests observed
256 transitions for all 30 combinations of five token pairs, three output
capacities and both special-token policies. The private result, including
the cleared error buffer, matched the ordinary decoder in every case.
[Decoder](../src/tokenizer_decode.rs) · [Transition and tests](../src/tokenizer_reply_utf8.rs)

Verus proves that an active transition implements one step of the existing
UTF-8 model. This covers completion of a multibyte scalar and rejection of
an unfinished prefix followed by a new invalid lead, which emits two
replacement characters. An inactive transition preserves all logically
pending bytes and emits zero bytes. The native replay checks the 296
instructions of the repair function and the 66 instructions of its wrapper
in both local release binaries. They read and write public offsets for common
entry layout, independent of byte, pending state and active flag. Replay with
`python3 proof/v3-oblivious-inference/check_reply_utf8.py BINARY`.
[Native repair replay](../proof/v3-oblivious-inference/check_reply_utf8.py)

### Fixed-address accumulation of the private answer

Every physical byte now takes one UTF-8 transition followed by a full pass
over the caller's output buffer. At each public output index, the pass reads
the existing byte, selects from the six possible emission bytes and writes
back to that index. Both tokens share one buffer and one logical byte count.
A final pass appends a replacement character if the last scalar is unfinished.
The decoder then scans the buffer once to retain the answer or clear it on
error. It reports the first error in token order, including when a capacity
failure precedes an invalid token. Verus proves the returned text, error and
buffer contents for arbitrary caller capacities.
[Output accumulator and composition](../src/tokenizer_reply_output.rs)

On the local private-record executable and the staged checkpoint client, the
native replay counts **46,107,065 retired instructions** from entry into
`decode_for_delivery` through its return for the enrolled 256-byte output buffer.
This static count includes record validation, both full vocabulary lookups,
all 256 physical byte transitions, 257 emission passes, the final buffer scan
and the return of a private length and status in registers. The replay resolves the call from each executable's main function through
its ELF relocation. Both callers supply the 256-byte capacity. Refusal, invalid token and
insufficient capacity return zero length. A genuine empty answer returns a
success status. Verus proves every unused output byte is zero, including the
whole buffer for refusal and errors, for arbitrary caller capacities.
Replay with `python3 proof/v3-oblivious-inference/check_reply_output.py BINARY`.
Changing the length mask from AND to OR failed replay. Reversing the caller’s
answer-presence branch or lowering its capacity to 255 also failed replay.
[Native output replay](../proof/v3-oblivious-inference/check_reply_output.py) · [Wire contract](../src/v3_wire.rs)

A checked scan of the enrolled vocabulary bounds each token’s contribution
to repaired text, including the bytes reserved for finishing a partial
UTF-8 scalar, by 128 bytes. Verus proves that a sufficiently large buffer
completes every feed for a valid token and that increasing its capacity
preserves the pending state and emitted bytes. Thus a 256-byte buffer has
the same private result as the previous 1,024-byte buffer for every complete
wire record. Two copies of token 56940 produce 256 spaces and attain the
bound. The shorter scans save 21,129,984 instructions per invocation against
the same typed delivery path with the larger buffer.

For every complete record, the answer edge is taken exactly when the wire
fields are canonical and both token ID words are below 151,669. The unused ID
word on a canonical one-token record is zero. The capacity-error handler is
unreachable on this vocabulary. Wire-valid IDs beyond the tokenizer vocabulary
still give a tokenizer error. This predicate describes the private decision at
the delivery site and conveys no additional information to the simulator.
[Capacity equivalence and table check](../proof/v3-oblivious-inference/answer_length.rs) · [Wire contract](../src/v3_wire.rs) · [Enrolled reader](../proof/v3-oblivious-inference/sealed_reader.rs)

A separate Linux hardware-counter check brackets that region in a fresh
private-record process. On one CPU, a calibration spanning ten prologue
instructions counted 11 with the terminating breakpoint. Across five records
(refusal, two short tokens, EOS, two maximum-width tokens and a tokenizer
error), a pass after prefaulting executable and stack mappings counted
46,107,066–46,107,067 including the breakpoint. A pass without prefaulting
counted 46,107,083–46,107,085. The variation in this
measurement remains part of any claim about actual host counters or timing.
Run `measure_reply_region.py BINARY` with Linux perf access, optionally
using `--calibration` or `--prefault`.
[Measurement](../proof/v3-oblivious-inference/measure_reply_region.py)

At equal entry layout and architectural progress, every ordinary prefix of
this routine has the same instruction and data-address sequence. The
stopped-view proof now reconstructs a sequence of audited invocations from
each observed entry layout, the instruction counts between observations, and
the observations themselves. It applies to a request reducer followed by a
reply preparation, including a final partial invocation. Reconstruction uses
only entries already observed. Execution outside the audited routines stays
in the observation history. [Segment reconstruction](../proof/v3-oblivious-inference/record_stopped_view.rs)

The normal private reader and staged client consume the length and typed
disposition directly in registers. Their first decision after return tests
whether there is an answer. Any non-answer disposition takes the same edge
to the diagnostic handler. A genuine empty answer takes the ordinary
delivery edge. The compatibility API still returns its original Rust result.
Diagnostics after the branch, actual write lengths and times, backpressure,
cleanup and host-selected stopping times still enter the full application
comparison.

The replay also passed on a local build of the shared genuine/cover client
with early cutoff, verified canonical batching and the specialized supervised
worker. It resolves both role calls from the common main function and checks
the genuine role's call to the reply decoder. The addressed reference used
by the cover has its own binary and enrollment. The direct-slot proof accepts
the production 256-byte scratch array under the checked table predicate and
the original 1,024-byte scratch array, keeping the same returned-record cut.
Under the direct-slot worker and checkpoint premises, a stopped recipient
has a decoded answer exactly when decoding has returned and the wire
predicate holds for the evaluated Qwen record. This includes a completed
zero-length answer. A stop before decoder return has no decoded answer.
[Shared-client staging](../proof/v3-oblivious-inference/stage_shared_client.py) · [Direct-slot return](../proof/v3-oblivious-inference/checked_slot_decoder.rs)

Two independent builds of the static fixed-record checkpoint client produced
SHA-256 `0a4d5f44a55071a4dca4c1455a67190b8fd2f62b4b3f36d57b8dc17fe0beb8c5`.
Its reply replay gives the same 46,107,065 instructions. On December 6, 2026,
that client completed two non-debug Nitro epochs with the enrolled
separate-deadlines service image and policy. Both used `Привет!`.
At the 210-second checkpoint the observer received readiness 1 after
225,713 ns and the client returned `Прив`. At the 30-second checkpoint the
observer received readiness 0 after 242,834 ns and the client exited with
no private output. Both epochs completed the 46-byte authenticated response
and 32-byte receipt. On the relay's own clock the final client EOF arrived
at 210.0054 s and 183.1197 s respectively. That observation remains in the
stopped host view even when no answer is delivered.
Replay checks the signed service offer, challenge, response receipt, TCP
transcript, client hash recorded by the host and enclave cleanup. Changing
the nonce or signed offer failed verification. The client remains in the
trusted-host portion of this profile.

Build with `build.sh DEST --timed-request --readiness-checkpoint --fixed-checkpoint-record`.
Run `check_reply_output.py CLIENT` and
`replay_session.py OFFER_VERIFIER bounded-reply-cyrillic-fixture --fixture-case cyrillic`
from the proof directory. Both epochs exercise the genuine fixed-record checkpoint profile. The joint law for the receipt-time application and
its cover, including adaptive stops and private deliveries, remains open.
The deployment-wide distinguishing-advantage upper bound remains 1.
[Ready epoch](../proof/v3-oblivious-inference/bounded-reply-cyrillic-fixture/replay.json) · [Missed checkpoint](../proof/v3-oblivious-inference/bounded-reply-miss-cyrillic-fixture/replay.json) · [Development profile](../proof/v3-oblivious-inference/development_profiles.py)

### Continuing risk after a matched observation

For each allowed host action at a pair of related states, let $m$ be the
total matched probability mass and $c$ the matched mass on which at least
one execution can still produce observations. Each positive match must
agree on the public observation and the selected recipient observation at
this action. If continuing pairs have future advantage at most $f$, the
current advantage is at most $1-m+cf$. An edge counts as terminal only
when both successor observation trees have zero arity. A missed checkpoint,
client exit or receipt by itself does not establish this condition.

The recurring-budget theorem turns per-action witnesses satisfying
$1-m+ce\le e$ into the invariant used by both the finite-horizon and
eventual-stop receipt theorems. It permits the host to choose the next
action from the observed history. For example, if each continuing state
and action has at most 1/100 unmatched mass and at most 1/2 continuing
matched mass, a budget of 1/50 suffices at every horizon. Those fractions
illustrate the premise. They have not been established for the deployment.
Dropping the continuing-mass term from either the local rule or the
recurring rule failed verification. [Conditional budgets and stopped-game bounds](../proof/v3-oblivious-inference/staged_joint_kernel.rs)

The shared-client development build also uses a single zero-sized error
for all non-answer reply dispositions. Its public stderr already had one
generic message. The earlier genuine role still selected and allocated
an internal error string. In the new linked client every non-answer takes
the same instruction path to one fixed error vtable, wipes 256 text bytes
and both token words, then enters ordinary cleanup. A successful length
from zero through 256 reaches the release routine. The native replay checks
both edges. Reversing the presence test or shortening the wipe to 252 bytes
failed replay. The full application comparison still includes release,
clocks, I/O and subsequent cleanup. [Shared client staging](../proof/v3-oblivious-inference/stage_shared_client.py) · [Linked branch and wipe replay](../proof/v3-oblivious-inference/check_reply_parser.py)

Replay passed on the local dynamically linked client and the static shared
client built with the pinned container. The static client SHA-256 is
`731ac9c9cb964b2c185b327b5a493ddcba5fdf572d9fd9e4a3c6c8d7d462fee9`
and its encoder SHA-256 is
`c4f6ab37f833e379d2b33d3861e35d43fde73684ff82a70a6cda4236ca7d71e4`.
Both are development build measurements. The signed fixed-record captures
above used a different client. The deployment-wide upper bound remains 1.

### Fixed-round addressed evaluation

The addressed helper's ordinary `prepare` command now uses the same
262-round evaluator as the service. It evaluates the full request even
when token preparation refuses it. Each round selects real or dummy input
and saves the genuine predictions. The earlier helper ran ordinary
generation over the used prompt tokens and could finish on EOS. The
revised helper reproduces its complete 16-byte record for `Привет!`.
With the pinned Qwen weights, both records decode to `Прив`.
Prompt I/O, token preparation, loading weights and competition for CPU
and memory still enter the deployment comparison.

On admitted input, Verus proves that the evaluator's returned record
preserves the direct-slot worker invariant at every registration time.
The invariant covers a candidate arriving after the cutoff or after
another record already won. Changing the returned record before
registration failed verification. The native check follows both the
ordinary and standby entry paths to the fixed evaluator. Its generator
check covers 127 reachable instructions around the decoder step, including
both loop back edges, with the private token allowed as a step argument.
The decoder step's implementation and physical timing have separate
obligations. [Worker proof](../proof/v3-oblivious-inference/checked_slot_decoder.rs) · [Helper replay](../proof/v3-oblivious-inference/check_fixed_round_reference.py)

The sealed reader uses one borrowed error message for every semantic
non-answer. On the measured ELF the non-answer branch constructs the
result with fixed stores and a fixed read-only address. Refused and invalid
token records produced identical exit status, stdout and stderr. An EOS
record returned success with empty stdout, and the two longest token
contributions produced exactly 256 bytes. The reply replay checked
46,107,065 instructions through decoder return on this helper.
[Addressed helper](../examples/v3_private_record.rs) · [Branch replay](../proof/v3-oblivious-inference/check_reply_parser.py)

Two non-debug Nitro epochs used this helper, the shared static client and
the same enrolled image at the 210-second cutoff. The genuine request
was `Привет!`. The cover sent `hello` publicly and evaluated `Привет!`
for the addressed recipient. Both receivers observed readiness 1 and
eventually read the eight UTF-8 bytes of `Прив`, in reads of one, three
and four bytes followed by EOF.

At a stop 401 ms after each receiver's own readiness receipt, the genuine
receiver had all eight bytes and the cover receiver had one. The third
genuine read had already returned and the second cover read had yet to
start. Thus even the same eventual bytes and read widths can give different
recipient observations at an allowed stop. A single pair establishes this
trace difference. Estimating its probability or deriving a deployment-wide
advantage requires a law for these events jointly with the host history.
The unconditional distinguishing-advantage upper bound remains 1.
[Measured image](../proof/v3-oblivious-inference/fixed-round-recipient-image.json) · [Paired replay](../proof/v3-oblivious-inference/fixed-round-recipient-fixture/replay.json) · [Replay instructions](../proof/v3-oblivious-inference/README.md#replay-the-fixed-round-recipient-pair)

### Preloaded addressed prompt

The `preloaded-recipient-v1` helper reads a 65-byte input envelope and
uses the shared client's staged tokenizer. The length selects at most 64
payload bytes. An out-of-range length selects an empty prompt for the
tokenizer and suppresses its result. After tokenization the helper always
calls the fixed request encoder and masks all 1,052 bytes. The following
262 inference rounds therefore receive the genuine envelope on admission
and an all-zero envelope on refusal.

The Verus refinement covers every combination of length and payload.
It proves that changing unused payload bytes preserves the entire token
envelope and that every pair of refused inputs produces identical bytes.
Dropping the length check before accepting a tokenizer result failed
verification. The linked x86 reader requests 65 bytes from the Rust
reader, selects the tokenizer length with a conditional move, and masks
all 1,052 encoded bytes at fixed addresses. It still branches on tokenizer
success when loading the count. With one complete envelope preloaded, the
Linux traces for empty, Cyrillic and overlength inputs each showed one
buffered read requesting 8,192 bytes and returning 65. Short reads, I/O
errors and their timing remain visible deployment events.
[Input proof](../proof/v3-oblivious-inference/preloaded_request_proof.rs) · [Linked reader check](../proof/v3-oblivious-inference/check_preloaded_recipient.py)

With the enrolled tokenizer tables and native floating-point assumptions,
the application proof connects this input boundary to evaluation and
candidate registration. Every valid UTF-8 payload of declared length at
most 64 takes the tokenizer's success branch. Its response equals the
specified Qwen result at the sampled cancellation bit, and the worker
invariant holds for every registration time. Every overlength or invalid
UTF-8 envelope reaches the evaluator and returns the refusal record.
Changing the prepared request before evaluation failed verification.
[Application composition](../proof/v3-oblivious-inference/preloaded_candidate.rs)

Two fresh non-debug Nitro epochs at the 210-second cutoff returned
readiness 1 and the addressed answer `Прив` for `Привет!`. The cover's
public prompt was `hello`. Replay verified both signed identities and
recomputed the private record with the independently rebuilt helper and
sealed checkpoint. At 400.5 ms after their respective readiness receipts
the genuine recipient had eight bytes and the cover recipient had one.
At 899.9 ms the cover recipient had observed EOF and the genuine
recipient had yet to enter its EOF read. Each observation concerns this
pair. The probability of these observations jointly with the public host
history at an adaptive stop remains open. The unconditional deployment
advantage upper bound remains 1.
[Paired replay](../proof/v3-oblivious-inference/preloaded-recipient-fixture/replay.json) · [Read-prefix regression](../proof/v3-oblivious-inference/test_dispatcher_reads.py)

### Verified preparation in the addressed executable

The `verified-recipient-v1` helper compiles the same `prepare` function
checked by Verus. Its reader owns the 65-byte input, 136-byte template and
261-word token scratch in zeroizing buffers. Every complete input runs a
64-position UTF-8 scan, a 136-byte template sweep, tokenization, wire
encoding and a final 1,052-byte mask. Valid input selects its declared
text. An invalid byte sequence or excessive declared length selects the
empty prompt for tokenization and masks the resulting request to zero.
The application proof uses the enrolled vocabulary and normalization
tables to establish tokenizer success even on this dummy computation.
The evaluator still receives the refusal envelope. Changing the mask
to accept an invalid UTF-8 payload failed verification.
[Executable preparation](../proof/v3-oblivious-inference/preloaded_request_proof.rs) · [Application composition](../proof/v3-oblivious-inference/preloaded_candidate.rs)

Two release builds produced helper SHA-256
`6500a8d75cf515a44ae487af2f56a535ea6fa9af961063e628e54c10e71ca425`.
The linked check counts 7,416 instructions in the outer preparation
routine, including the two scans and the complete wire encoder. It
counts the call to the tokenizer as one instruction. On every complete
input the branch that retrieves the tokenizer count falls through under
the table assumptions. The final mask reads and writes each request byte
exactly once. The native checks cover both mask values, truncated input
and a complete input with its writer held open. The tokenizer's internal
trace and Linux I/O timing have separate obligations.
[Linked code replay](../proof/v3-oblivious-inference/check_verified_recipient.py)

Inside this helper's tokenizer, each full merge lookup reads the four
words of every one of the 151,387 enrolled rows in a public midpoint
order. The empty interval takes 21 instructions. Visiting a midpoint
takes 83 instructions plus its two child traversals. There are 151,388
empty leaves, giving 15,744,269 instructions per full lookup for any token
pair. This accounts for one component of the tokenizer's execution.
[Linked lookup check](../proof/v3-oblivious-inference/check_verified_recipient.py)

One non-debug Nitro cover epoch sent the public prompt `hello` and
evaluated the private arithmetic fixture padded to 64 bytes. At the
210-second checkpoint the receiver obtained readiness 1. The addressed
answer was `2 +` and the ordinary output was empty. Replay verified
the signed enclave identity and reproduced the private record using
the independently built helper and sealed checkpoint. The probability
of each stopped joint host and recipient observation remains open. The
unconditional deployment advantage upper bound remains 1.
[Hardware replay](../proof/v3-oblivious-inference/verified-recipient-fixture/replay.json)

In the addressed executable, the formatter passes 261-word character
and output buffers. Those public capacities select the record-wide
reducer. On this path each input first performs 261 full merge lookups
and then performs two per round for 260 rounds. The resulting 781
lookups are part of an exact **12,306,838,201 instructions** in the
reducer. The linked two-run analysis checks that its conditional jumps
and data addresses agree for equal entry bases, including its nested
table and workspace sweeps. These counts apply to a completed reduction.
The source proof establishes tokenizer success for every complete
addressed envelope under the enrolled tables, including when an invalid
envelope selects the dummy prompt.
[Record path and address check](../proof/v3-oblivious-inference/check_record_request_native.py) · [Addressed dispatch](../proof/v3-oblivious-inference/check_verified_recipient.py)

Packing the record before reduction still has a variable caller path.
Across all control-flow paths consistent with the verified sequence of
261 schedule reads, length scans, and stores, its instruction count is
in a set of 23,204 totals from 28,648,171 through 28,671,688. This is
an overapproximation of the totals achievable by prompts. It includes
3,061,008 instructions for the stores. Serialization after reduction
costs a further 1,381 instructions.

The remaining packing branches select an added token or an ordinary text
segment, start the next piece, continue its bytes, or enter padding.
For example, within an ordinary segment the piece model consumes
`abc` as a run of letters and `123` as three one-digit pieces. The
piece loop therefore visits three separate starts for the digit input.
Both inputs still consume the same total of 261 read/scan/store cycles.
The store scans all candidate positions and uses masks to select the
update. Hiding the destination this way leaves the caller's piece-start
and continuation branches visible in its instruction trace.
[Piece model](../src/tokenizer_pieces.rs) · [Packing loops](../proof/v3-oblivious-inference/ordered_record_pack.rs)

For the addressed helper, 356 packing-caller instructions lie on paths
that can return normally. Of these, 176 have a data address, including
the implicit stack accesses of calls, pushes, pops and returns. At each
instruction that address is determined by the entry stack pointer or the
entry view descriptor. The only descriptor offsets are 0, 8, 16, 32 and
40 bytes. The analysis tracks the saved descriptor through stack spills,
including across calls that update the credit counters. It rejects a
reload if a caller or callee write may overlap the saved pointer. Thus
each prefix of an ordinary caller instruction path determines its caller
data-address prefix for given entry bases. The instruction path itself
can depend on the prompt. The joint distribution of those paths, host
timing and recipient observations remains open.
[Packed-path accounting](../proof/v3-oblivious-inference/check_pack_totals.py)

### Readiness socket ownership

For new `verified-recipient-v1` epochs the supervisor binds the readiness
socket in a fresh mode-0700 directory under the capture container's
`/tmp`. The client receives the live pathname at launch. The session
directory holds the enrollment evidence. At enrollment the supervisor
checks the socket type, owner, bound name and directory permissions.
Linux denied a connection by an unprivileged process running as a
different UID. The enrolled UID subsequently delivered its notification
to the same receiver. The supervisor removes the endpoint and directory
on ordinary teardown. This closes one route for other UIDs to reach the
queue by pathname. Same-UID tasks, processes with overriding capabilities,
already-held descriptors, the publication timer and the addressed writer
still need a deployment-wide ownership argument.
[Supervisor binding](../proof/v3-oblivious-inference/checkpoint_observer.py) · [Linux control](../proof/v3-oblivious-inference/test_private_notification.py)

A genuine non-debug Nitro epoch with the 64-byte arithmetic fixture
reached readiness 1 and returned `2 +`. Replay checked the signed
enclave identity and matched the private-directory evidence to the
enrolled receiver. The supervisor recorded the directory ownership.
[Single-epoch replay](../proof/v3-oblivious-inference/verified-recipient-fixture/private-notice-genuine.json)

### Fixed-position packing of the tokenizer record

For the measured `fixed-position-recipient-v1` profile, the packer visits
every one of the 261 normalized byte positions in order. A special token
emits one vocabulary ID. An ordinary piece emits its constituent byte IDs
with a shared group number. Padding and subsequent bytes of a special
token suppress emission through a mask. Each case performs the same
schedule read, piece-length scan and slot-store sequence. The source proof
relates every output slot to the existing tokenizer partition, including
for empty input and multibyte UTF-8.
[Verified packer](../proof/v3-oblivious-inference/fixed_record_pack.rs)

Across the pinned client, encoder and addressed recipient, the compiled
packer has one loop back edge taken 260 times. Its other conditional jumps
lead to bounds failures excluded by the source preconditions and invariants.
The caller reads the view descriptor at four fixed offsets and otherwise
accesses its stack at fixed offsets. Including the called kernels,
packing executes exactly 28,679,502 instructions per completed record.
The application proof checks with the new inference export. Equating the
joint observations of the surrounding tokenizer, host, and recipient across
the two roles remains open. The unconditional deployment distinguishing
advantage upper bound is 1.
[Linked checker](../proof/v3-oblivious-inference/check_fixed_record_pack.py) · [Image measurements](../proof/v3-oblivious-inference/fixed-position-recipient-image.json)

The native checks also follow the Unicode decomposition, canonical ordering,
composition, normalized-byte placement, Unicode-category and added-token
scans in all three binaries. On the successful bounded path the caller that
coordinates byte emission, packing and reduction executes 3,538 instructions
with each call counted once. In the addressed helper, the outer preparation
executes 7,416 instructions when its tokenizer call is counted once and
its wire encoder is expanded. These counts have different boundaries and
cannot be added to obtain a full tokenizer trace.
[Normalization checker](../proof/v3-oblivious-inference/check_record_normalization.py) · [Recipient checker](../proof/v3-oblivious-inference/check_verified_recipient.py)

A genuine non-debug Nitro epoch for this image produced readiness 1 and
the answer `2 +` on the 64-byte boundary case. Replay checked the signed
enclave identity and the private notification binding at the 210-second
checkpoint.
[Genuine replay](../proof/v3-oblivious-inference/fixed-position-recipient-fixture/genuine.json)

In the corresponding non-debug cover epoch the public transport used
`hello` and the private recipient received `2 +`. The genuine and cover
runs both reported readiness 1. At a stop 400.5 ms after each run's
readiness observation, the genuine reader had received all three bytes.
Both writers had completed the three-byte write by this stop, at 399.109 ms
and 399.936 ms in the genuine and cover runs respectively. The genuine
reader's second read returned at 400.062 ms. The cover reader began its
second read at 400.895 ms, so it could have received at most its first
byte at the stop. These times locate the difference in what the reader had observed.
They do not identify why the reader ran later. The observed runs establish
a possible difference in the recipient's byte prefix. The probability
of that difference across deployment executions remains open.
[Paired replay](../proof/v3-oblivious-inference/fixed-position-recipient-fixture/pair.json)

Two obligations connect this candidate to the deployment security theorem.
First, compose the linked tokenizer checks across stage boundaries, including
the library calls and address-layout assumptions, for every admitted or
canonically refused input. Second, for every permitted host action and
observed history, bound the joint probability of the public transcript,
readiness, and recipient bytes, read boundaries and EOF at the chosen stop.
This second obligation also needs the deployment's ownership, scheduling
and transport assumptions. The existing conditional theorem propagates
such per-action bounds through subsequent stops.
[Conditional application theorem](../proof/v3-oblivious-inference/staged_joint_kernel.rs)

The fixed-position ELF check now accounts for the eleven library calls
in Unicode ordering and byte emission, including their CPU-specific
implementations. The only output copy in the emission caller transfers
all 261 token words. On all three pinned ELFs, the glibc resolvers use the
loader's CPU feature record. The two-run check propagates equality through
every selectable implementation and validates the conditions and addresses
of branches, indexed transfers, masked stores and string operations. This
closes the library-body obligation at those call sites under equal public
layout, CPU configuration, libc tuning and transaction state. The other
tokenizer stage boundaries and deployment observation law remain open.
[Call-site checker](../proof/v3-oblivious-inference/check_tokenizer_memory_calls.py) · [Library trace checker](../proof/v3-oblivious-inference/check_tokenizer_libc.py)

The emission caller now has a byte-level symbolic replay on all three
fixed-position binaries. For the canonical successful call and equal public
layout, it derives each caller branch and effective address while keeping
the normalized length private. It checks that the packer consumes the
schedule and category rows for the same normalized bytes, that the reducer
receives the packer's slots, and that all 1,044 serialized bytes reach the
designated output buffer. The caller executes 3,538 instructions with the
14 calls counted once each. The callee summaries rely on the corresponding
buffer contracts. This result covers the emission caller's stage boundaries.
[Emission trace checker](../proof/v3-oblivious-inference/check_emission_trace.py)

For the fixed-position packer, the bitvector proof links the nine compiled
slice bounds branches to the source schedule and piece-width contracts.
Starting at any physical iteration in the endpoint invariant, the linked
instructions construct the specified piece window, take all nine ordinary
edges and preserve the endpoint invariant. This closes the bounds-branch
obligation for the three enrolled binaries under the canonical input and
layout assumptions. [Native bounds proof](../proof/v3-oblivious-inference/check_pack_bounds.py)

The canonical ordering stage derives its stack buffers and addresses from
the caller's entry layout. Across all three enrolled binaries the linked
caller checks 133 decomposition rows, four lookup and insertion calls per
row, and 165 writes to the scalar buffer. The source capacity contract
supplies the successful return edge. [Ordering trace](../proof/v3-oblivious-inference/check_ordering_trace.py)

In the admitted-ordering build candidate, the canonical formatter's proven
capacity bound allows the ordering routine to return a scalar count
directly. The ordinary tokenizer retains the capacity error for its wider
input domain. The three candidate binaries use 13,781 ordering caller
instructions and pass the count directly to composition. Deployment
evidence and the stopped-observation bound still refer to the enrolled
profile. [Source proof](../proof/v3-oblivious-inference/admitted_ordering.rs) ·
[Candidate build check](../proof/v3-oblivious-inference/check_admitted_ordering.py)

The same candidate proves that the complete UTF-8 encoding fits the
261-byte workspace before emission. This removes the runtime validity and
overflow decisions from the canonical emitter. Each of its 165 scalar
slots visits all 261 destination positions. On the three candidate ELFs,
the emitter and placement checks propagate equal public addresses and
branch conditions across two executions with arbitrary private contents
and counts. The emission caller passes the resulting byte count directly
into the packing path. These checks cover architectural execution under
the specified public layout. Deployment timing and the joint observation
at an adaptive stop remain open. [Verified UTF-8 emitter](../proof/v3-oblivious-inference/admitted_bytes.rs) ·
[Native checker](../proof/v3-oblivious-inference/check_admitted_ordering.py)

In the preloaded candidate the genuine and cover paths, mailbox encoder and
verified recipient call the same fixed-record encoder. Its return value
tells the client whether the original record was admitted. On a malformed
or oversized record it tokenizes a valid empty user prompt, serializes all
261 token slots, then masks every one of the 1,052 wire bytes to zero.
The emitted code uses 7,416 instructions from record entry through return
with both input scans and the wire serializer expanded and the tokenizer
counted as one call. This count applies to all complete 65-byte records
under the enrolled-table success theorem. Stream reads, private owner
coordination, admission-gated transport and recipient delivery have
separate observations. The candidate has no deployment timing bound.
[Linked record checker](../proof/v3-oblivious-inference/check_refused_records.py)

For the shared-record candidate, the authenticated sender proof now calls
the same encoder as the linked client. Its exchange interface preserves
every possible record length byte and all 64 backing bytes. Lengths outside
the byte range map to an oversized refusal. Under the enrolled-table
assumption the sender enters the framed request operation exactly when
both semantic admission and owner permission hold. A successful operation
binds the Qwen request to the authenticated ciphertext. Refusal leaves
the transport I/O history unchanged. This result concerns the request
transport. The cover owner's private decision read and the public release
wait precede that decision in the client. [Sender proof](../proof/v3-oblivious-inference/canonical_client_send.rs)

In client `740b200a`, the checked paths from both role entries to their
checkpoint request calls must pass the full-record read, semantic
preparation, successful public wait and admission gate in order. The cover
role must also write the private preparation cue and read the owner decision.
The check tracks each of the 65 copied input bytes, including the length byte,
and the 1,052-byte slice passed to the checkpoint. Redirecting the wait-error
path to that call fails the reachability check.
[Client path checker](../proof/v3-oblivious-inference/check_refused_records.py)

Client `269e46c8` keeps the admission-gated send and executes the same
checkpoint publication operation on every successful receive. In both
roles it takes the slot lock, reads the clock and stores the response and
its eligibility bit. Qualification and a sample before the deadline are
both required for delivery. A failed receive, a clock failure and
contention on the mutex have distinct execution paths. The native check
also follows the slot into the genuine readiness latch and the cover
owner's decision byte. [Checkpoint checker](../proof/v3-oblivious-inference/check_refused_records.py)

The admitted-ordering checker now follows the canonical buffers through
decomposition, ordering, composition, byte emission, added-token recognition,
category lookup, packing, BPE and serialization on all three candidate
executables. The two-run checks allow different private bytes, scalar
counts and token matches. They assume equal public layout and compatible
CPU and library state. [Joined native checks](../proof/v3-oblivious-inference/check_admitted_ordering.py)

A serial reader's syscall brackets determine either one possible returned
prefix at a fixed stop or two, depending on whether a read straddles the
stop. The checked theorem includes returned chunk boundaries and EOF. It
gives the sharp acceptance interval for a specified test and a weighted
law of reports. A single straddling bracket permits opposite outcomes
for the same bytes. A bound on adaptive deployment observations still
requires a probability law or a validated coupling for the host, service,
checkpoint and recipient together. [Read brackets](../proof/v3-oblivious-inference/recipient_return_brackets.rs) · [Conditional application proof](../proof/v3-oblivious-inference/staged_joint_kernel.rs)

The solver also checks the values computed by the two compiled UTF-8
scans against the source recurrence, with all four incoming state bits
and all four input bytes symbolic. The compiled retention mask keeps
exactly the selected input bytes and the SIMD suffix sweep preserves
each nonselected window. Together with the checked formatter prefix
and return length, these results bind the input to canonical ordering
to the formatted user text, including the empty replacement on refusal.
[Compiled input and formatter checks](../proof/v3-oblivious-inference/check_record_utf8.py)

In the non-debug uniform-publication pair, both recipients obtained
`2 +` in reads of one and two bytes followed by EOF. Measured from the
public cutoff, the genuine and cover release gates ran at 500.389255 ms
and 500.382378 ms. The readiness receipts were observed at 101.832039 ms
and 100.695360 ms after cutoff. Changing the origin to receipt therefore
puts the gates 1.129802 ms apart even though their cutoff-relative times
differ by only 0.006877 ms. At receipt +400.5 ms both writes were
complete, the genuine reader had returned all three bytes, and the cover
reader had yet to enter its first read. This pair locates the observed
difference in the receipt and read timeline. It supplies no frequency
for that event across deployment runs. [Paired replay](../proof/v3-oblivious-inference/uniform-publication-recipient-fixture/pair.json)

On all three uniform-publication executables, the native slot writer
copies each of the first 261 reduced token words and counts precisely
the groups below 261. The proof lifts the four-lane loop on arbitrary
32-bit groups and token values, checks its horizontal sum and follows
the last scalar slot. Given the reduced-slot representation invariant,
this supplies the live count and zero-padded ID array required by the
emission caller. The wire replay then checks the tag, the big-endian
count and every byte of all 261 big-endian IDs. The existing final mask
preserves these bytes on admission and zeroes them on refusal. This result assumes the packed input to the reducer represents
the pieces of the normalized prompt. [Native serialization](../proof/v3-oblivious-inference/check_wire_serializer.py) · [Source wire contract](../src/v3_wire.rs)

The reducer checks link all 260 rounds to the chooser, compaction, three
token gathers and pair lookups. The chooser retains the first minimum
internal rank. The row update selects the previous edge, next edge,
shifted row or current row with the priority in the source, and computes
the internal-edge flag from the two new group IDs. The table checks bind
the bytes and merge ranks to the model files. Mutations that preserve
access patterns but change tie handling, token selection or row updates
fail these checks. The end-to-end claim still requires the value-level
invariants at the normalization and piece-packing boundary and the joint
deployment observation law. [Row updates](../proof/v3-oblivious-inference/check_reducer_rows.py) ·
[Table lookups](../proof/v3-oblivious-inference/check_table_values.py)

## Authenticated exchange for complete refused records

In the opt-in `--uniform-exchange-recipient` client, both roles wait for
the same public release before masking all 1,052 request bytes. Admission
preserves the encoded request. Refusal replaces every byte with zero,
including when the cover owner denies a valid prepared prompt. Both
paths call the ordinary authenticated request worker. The service treats
the zero body as an invalid inner request and runs its fixed 262-round
evaluation on safe inputs. A completed authenticated read goes through
the full response qualifier. The client combines that result with its
saved admission bit, so even a valid timely response to a refused prompt
cannot authorize private delivery. Input, wait and transport errors can
still interrupt the exchange. [Request and qualification masks](../proof/v3-oblivious-inference/uniform_exchange.rs) · [Compiled role entries](../proof/v3-oblivious-inference/check_uniform_exchange_entry.py) · [Service evaluation](../src/v3_wire.rs)

This change removes the skipped service exchange on a semantic refusal.
The authorized private output still distinguishes a delivered answer
from withheld output. Equal instruction counts for individual stages
also leave scheduling, I/O completion and the distribution of the joint
observations at an adaptive stop to be established separately.

The joined source proof follows a completed dummy exchange through its
authenticated frames, response receipt, checkpoint and finite recipient
read history. It also covers owner denial of an otherwise valid prompt.
The compiled Unicode combining-class lookup now checks its returned value
for every 32-bit scalar at each search node, including equality and both
recursive results. This connects one more normalization stage used by the
admitted and refused paths. [Refused exchange](../proof/v3-oblivious-inference/refused_exchange.rs) · [Native combining-class check](../proof/v3-oblivious-inference/check_combining_values.py)

On the enrolled service, sanitizing a complete 1,052-byte inner request
takes **8,418 x86 instructions** and encoding the 16-byte reply takes
**80**. Each count includes the routine's return. Both routines follow
the same branch and data-address sequence for every payload at the
enrolled widths and equal buffer bases. For a zero request, the sanitizer
passes count one and 261 zero token slots to the ordinary generator. Its
rejection bit survives generation, the scratch wipe and the cancellation
sample. The serializer therefore produces `V3A1` and twelve zero bytes,
irrespective of the generated token values. These counts exclude the
model, cryptography, transport and scheduling. [Service worker and codecs](../proof/v3-oblivious-inference/check_exchange_service.py)

The three enrolled prompt executables also agree with the source function
that classifies each four-byte normalized-text window. For every possible
window, the compiled classifier produces the specified scalar and width
and packs the letter, number and space flags into the correct byte lanes.
The native range lookup visits both children and selects the specified
result, including at the lower and upper endpoints. These checks bind the
values supplied to piece segmentation. [Category cache](../proof/v3-oblivious-inference/category_cache.rs) · [Native value proof](../proof/v3-oblivious-inference/check_category_values.py)

### Private work outside the fixed request and model loops

The trusted input owner still accepts raw bytes. In a local syscall trace
of the enrolled `mailbox-encode` executable, four files of repeated ASCII
`x` produced the following reads. The destination request size was 1,052
bytes in every case. The second read checks for EOF. The 65-byte case
already establishes overlength and skips that probe. A fragmented stream
can produce additional reads. [Owner input adapter](../proof/v3-oblivious-inference/stage_refused_records.py) · [Raw read contract](../tee/boundary/src/prompt.rs)

| Raw prompt length | Requested read sizes | Returned byte counts |
| ---: | --- | --- |
| 0 | 65 | 0 |
| 1 | 65, 64 | 1, 0 |
| 64 | 65, 1 | 64, 0 |
| 65 | 65 | 65 |

In the `uniform-exchange-recipient-v1` genuine client, an ineligible checkpoint result bypasses
the private text decoder. An eligible record enters the two-token decoder,
then releases its authorized byte prefix. The staged output dispatcher
used in those captures reads and copies that prefix until EOF and skips the data write
when the prefix is empty. The addressed reader can observe partial reads
and EOF. The experiment permits disclosure of the readiness bit and its
receipt time. A proof for this interface must account for the timing
and order of the remaining events as well. [Checkpoint reader](../proof/v3-oblivious-inference/stage_refused_records.py) · [Staged writer](../proof/v3-oblivious-inference/staged_dispatch.py) · [Addressed read loop](../proof/v3-oblivious-inference/dispatcher_reads.py)

The compiled piece reader scans all 261 cached rows when it reads a
private relative offset. For valid descriptor bounds, its accumulated
result is the complete selected row when the offset is live and the
empty row otherwise. The proof covers the scalar, width and all three
boolean fields and checks preservation of the lookup operands through
every iteration. [Piece row selection](../proof/v3-oblivious-inference/check_piece_row_value.py)

For the four public scan modes, the compiled loop now has a checked
transition for its first row and for an arbitrary subsequent row. This
connects the letter, punctuation, newline and space decisions to the
updated character count, consumed byte length, previous boundary and
last newline. The checker reads the mode targets from the executable
and checks the four words returned at the end of the 261-row sweep.
[Compiled scan proof](../proof/v3-oblivious-inference/check_piece_scan_value.py) · [Source scan contract](../proof/v3-oblivious-inference/fixed_piece.rs)

The compiled `charged_length` caller consumes one credit and selects the
source piece width. Its three gathers use byte offsets zero, the first
scalar’s width and the sum of the first two widths. The four scan calls
take the source model’s start indices, including the punctuation count
used to start the newline scan. A bitvector proof covers ASCII case folding,
the long-s contraction, number and letter precedence, punctuation with
trailing newlines, and whitespace runs that leave their last character
for the next piece. It checks the result for arbitrary returned scan
tuples and valid packed rows, so it also applies to the verified scan
outputs in the client, encoder and addressed reference. [Native width proof](../proof/v3-oblivious-inference/check_piece_length_value.py) · [Source piece contract](../proof/v3-oblivious-inference/fixed_piece.rs)

The `uniform-decode-recipient-v1` cover owner seals the enrolled verified
reference executable and sends its `encode-input` command one 65-byte
record. The first byte encodes the bounded length. The following 64 bytes
contain the prompt prefix and zero padding. The owner's original file
read and construction of this record still depend on the raw prompt.
Replay checks the two enrolled encoders produce identical 1,052-byte
requests for the captured cover prompt. [Owner](../proof/v3-oblivious-inference/candidate_owner_handoff.py) · [Replay](../proof/v3-oblivious-inference/canonical_candidate_replay.py)

The genuine client in this profile freezes eligibility under the original
checkpoint lock. After the authenticated exchange and joins succeed, it
runs the same 46,107,066-instruction text decoder on either the authorized
record or the fixed refusal record. Only an authorized answer can open
stdout. A late answer therefore incurs the decoder work while the original
zero receipt stands. Transport errors, lock contention, OS writes and
recipient EOF timing still enter the application proof. [Native proof](../proof/v3-oblivious-inference/check_uniform_decode.py) · [Source proof](../proof/v3-oblivious-inference/postcut_decode.rs)

For each of the 165 scalar positions, the compiled admitted UTF-8 emitter
computes the source four-byte encoding, its width and its live bit. The
261-position placement sweep changes exactly the selected byte lanes.
The bounded emitter additionally propagates invalid scalars and output
overflow. These checks cover the client, owner encoder and reference.
[Native byte-value proof](../proof/v3-oblivious-inference/check_normalized_byte_values.py) · [Admitted source](../proof/v3-oblivious-inference/admitted_bytes.rs)

At each of the 261 normalized-byte positions, the added-token caller
passes the remaining length only for a live opening angle bracket. The
compiled recognizer visits all 26 enrolled literal IDs in descending order.
A match replaces both the selected ID and its width. The caller checks the
result against the captured first byte and stores both fields into the
corresponding schedule row. These caller checks use the returned literal
match bit and the aligned window supplied by the two inner routines.
[Added-token caller proof](../proof/v3-oblivious-inference/check_added_caller_values.py)

The shared staged writer now reads directly into its 1,025-byte allocation
and makes one write after successful authorization, including for an empty
result. This removes the intermediate allocation and copy of every data
chunk. A nonempty result with zero readiness still fails before any write.
In local Linux traces, empty and two-byte results made one write each,
requesting zero and two bytes respectively. The source read count and the
kernel transfer size still vary with the actual answer. The signed
post-cutoff experiment series uses the earlier supervisor at `42b94b12`.
[Staged writer](../proof/v3-oblivious-inference/staged_dispatch.py) · [Authorization and I/O tests](../proof/v3-oblivious-inference/test_staged_dispatch.py)

On the signed uniform-exchange refusal pair, the staged writer had closed
before the guard began closing in both roles. The guard target, measured
from qualified receipt, was 898.167 ms in the genuine role and 899.425 ms
in the cover role. This 1.258 ms difference follows from the guard's
cutoff-relative deadline and the different receipt offsets. The final
EOF returns occurred 899.242 ms and 900.426 ms after receipt respectively.
These four times describe one paired execution. They do not establish
a distribution for receipt offsets or OS scheduling.
[Refusal archives and replay](../proof/v3-oblivious-inference/uniform-exchange-refused-fixture/README.md) · [Guard deadline](../proof/v3-oblivious-inference/writer_retirement.py)

The native Unicode composition proof now connects the pinned table lookup,
both Hangul composition rules, and the fixed destination sweep. At each
of 165 positions the compiled caller supplies the source combining class
and pair operands, computes merge and append eligibility, and updates the
starter, previous combining class and written count. An append overrides
a merge to the same destination in the underlying store routine. The
compiled canonical caller issues mutually exclusive merge and append
flags. [Native composition proof](../proof/v3-oblivious-inference/check_composition_values.py) · [Source rounds](../proof/v3-oblivious-inference/fixed_composition.rs)

The compiled scalar packer writes all 133 entries of the formatted input
batch. A bitvector proof follows each four-byte window through the vector
loop and the scalar tail, including continuation bytes and positions past
the private length. The next stage selects the decomposition length and
all four output lanes over 2,060 pinned table rows. The checker also
covers all 11,172 Hangul syllables and the inactive lanes used by subsequent
combining-class lookups. [Window packing](../proof/v3-oblivious-inference/check_scalar_pack_values.py) · [Decomposition values](../proof/v3-oblivious-inference/check_decomposition_values.py)

The current cover owner reads the raw private file into a zero-initialized
66-byte scratch buffer. The last byte detects overlength. It freezes a
65-byte record and supplies that same immutable object to the encoder
and the reference computation. Changing the source file after admission
therefore cannot change the model input. This removes the second pass
over a private-length prefix. Raw file reads still expose their actual
return counts. [Owner capture](../proof/v3-oblivious-inference/candidate_owner_handoff.py) · [Snapshot test](../proof/v3-oblivious-inference/test_candidate_owner_handoff.py)

The uniform-decode cover also accepts `--private-record FILE` in place of
`--private-prompt FILE`. This file contains exactly 65 bytes, including the
length byte, and the owner passes them unchanged to both private computations.
Complete files with different logical lengths follow the same file framing.
Malformed file sizes fail before admission. Replay requires the recorded
input format and compares the actual record's encoded request to the pinned
raw encoder for the corresponding prompt.

In the enrolled uniform-decode guest, every ordinary worker path to request
decoding or model generation passes through the successful floating-point
initializer. The worker sets MXCSR to `0x1f80`, loads x87 control `0x037f`,
clears pending x87 exceptions, and checks both control words. A failed
readback cannot reach either call. The checker inventories 738,980 executable
bytes and exhausts all 4,096 prior/raised SIMD exception-flag combinations.
This closes the masked arithmetic-exception case under ordinary execution
and OS preservation of the worker's FP state. Operand latency and external
interrupts remain in the deployment timing question.
[Enrolled guest check](../proof/v3-oblivious-inference/check_exchange_fp.py) ·
[Worker dominance proof](../proof/v3-oblivious-inference/check_specialized_initializer.py)

On current uniform-decode genuine captures the trusted harness selects a prebuilt 65-byte fixture record before opening the epoch. The parent's pipe write and the client's read each transferred all 65 bytes in the archived admitted and refused allocation-free client runs. The native client can receive a fragmented record. The compiled checker follows its remaining byte count and destination pointer through Linux File reads, including EOF and EINTR. Under the stream-transfer contract, the proof connects the resulting private bytes to authenticated request preparation, send failure, response and receipt. Incomplete input cannot begin the application exchange. A complete overlength or malformed UTF-8 input can send the masked refusal and cannot qualify a private output record. This concerns application traffic after authentication. The two captures give no distributional bound for fragmented reads or their times. [Input and exchange proof](../proof/v3-oblivious-inference/refused_exchange.rs) · [Compiled cursor check](../proof/v3-oblivious-inference/check_preloaded_input.py) · [Genuine admitted capture](../proof/v3-oblivious-inference/allocation-free-withheld-fixture/admitted/genuine.json) · [Genuine refused capture](../proof/v3-oblivious-inference/allocation-free-withheld-fixture/refused/genuine.json)

For the uniform-decode cover client, the verified exchange reads a 65-byte record, sends the one-byte cue `P` to the owner, prepares the request, and reads a one-byte owner decision. With complete input and public release, the client can send an authenticated request for either decision. A refusal selects the fixed fallback body. A missing record, decision or release suppresses the application request. The compiled check binds both input reads to the same cursor implementation, and raw replay checks that the parent supplied the record before starting the owner thread. The proof assumes the stream and authentication contracts and leaves elapsed time open. [Cover exchange proof](../proof/v3-oblivious-inference/refused_exchange.rs) · [Parent trace replay](../proof/v3-oblivious-inference/canonical_candidate_replay.py)

The local cover ticket worker now snapshots the private record on both ticket values under the producer lock. Preparation records the strict deadline comparison when it installs the record. The worker performs a bitwise AND with the ticket and saves the same two fields even when it withholds the answer. Admission and ticket replies reuse one byte at a fixed offset in the worker's own buffer. The direct handoff proof gives identical modeled states at every prefix when replacing the authorized-only snapshot with this unconditional private snapshot, assuming a qualified positive notification matches the latched bit. A live test checks that an enrolled child sending a positive notification after receiving a zero ticket cannot publish an already prepared record. Interpreter internals, system calls and time at which threads acquire the lock remain outside this equivalence. [Ticket worker](../proof/v3-oblivious-inference/addressed_reference.py) · [Handoff equivalence](../proof/v3-oblivious-inference/joined_slot_handoff.rs) · [Enrolled child test](../proof/v3-oblivious-inference/test_cover_ticket_enrollment.py)

The cover admission proof connects two distinct inputs. The owner classifies the pinned encoder's 1,052-byte output for its private record, while the client prepares the fixed public `hello` preload. Under the encoder contract and ordered delivery on their private socket, a completed client acquisition reads exactly the decision for the owner's private input. After public release, a successful send authenticates the cover request for an admitted private input or the all-zero request for a refusal. Arbitrary bytes queued after the decision cannot change this choice. Replay of new owner captures checks two one-byte sends at the same buffer address in the worker, the first after the prompt query and the second after the ticket. It checks addresses and widths within each execution. Elapsed time, address distributions between executions and the general OS stream contract remain outside that check. [Owner-to-client proof](../proof/v3-oblivious-inference/refused_exchange.rs) · [Socket trace replay](../proof/v3-oblivious-inference/canonical_candidate_replay.py)

After a successful cover request send, the client duplicates stdin and writes one byte, `A`, to the owner. The compiled control-flow check follows the successful send, descriptor acquisition, file write and close up to the response reader in both uniform-decode client binaries. The file check follows the buffer pointer and remaining width through the Linux write and EINTR retry. The application proof carries the private input decision through response authentication, the response receipt, the checkpoint and every finite prefix of addressed reads. With ordered delivery on the owner stream, a refused private input yields zero addressed bytes even when the client acknowledges a delivered response. Under the private worker's registration contract, any nonempty addressed prefix comes from rendering its uncancelled Qwen result on the private input. The proof allows arbitrary return times and makes no quantitative claim about their distribution. [Cover exchange](../proof/v3-oblivious-inference/refused_exchange.rs) · [Compiled cue](../proof/v3-oblivious-inference/check_uniform_exchange_entry.py) · [File cursor](../proof/v3-oblivious-inference/check_preloaded_input.py)

The recipient replay brackets the elapsed time from kernel pipe publication to each positive read and from the final writer close to EOF. For a pipe event in `[lo, hi]` and a subsequent return in `[begin, end]`, the possible elapsed times range from `max(0, begin − hi)` to `end − lo`. Each endpoint is attainable under these two brackets and the ordering constraint. Adding a constant offset to a role's clock leaves its elapsed times unchanged.

| Signed receipt-timer pair | Genuine minus cover from final close to EOF return | Genuine minus cover from final close to the clock sample after EOF poll |
| --- | ---: | ---: |
| Admitted | 256,401 to 1,426,959 ns | 331,778 to 1,358,913 ns |
| Refused | 119,001 to 1,994,047 ns | 174,961 to 1,345,773 ns |

The post-poll sample precedes the final read syscall. These intervals therefore localize part of the difference to the period after pipe closure and before issuing that read. They measure the traced recipient, including OS scheduling and instrumentation. Across the admitted and refused reader returns together, the smallest worst-case error compatible with one common clock shift was 34,085 ns in this campaign and 819,678 ns in the previous allocation-free campaign. Each figure describes four captured epochs. The current reader performs the same mask checks for all valid poll results and defers decoding the fixed-width FIONREAD counts until EOF. Those reader changes postdate these captures. [Replay arithmetic](../proof/v3-oblivious-inference/dispatcher_reads.py) · [Elapsed-time proof](../proof/v3-oblivious-inference/receipt_time_profile.rs) · [Archive regression](../proof/v3-oblivious-inference/test_allocation_free_withheld_fixtures.py)

Both roles run the staged recipient loop in the supervisor's main thread. The reader preallocates buffers of 1, 3, 1,024 and 1,024 bytes and reads directly into them. It assembles and formats the returned prefixes after EOF. For a single atomic publication of up to 1,024 bytes, Verus proves reconstruction for every payload length and every possible value in the unused buffer suffixes. The kernel still copies the delivered byte count, and the recipient still stops on EOF. The replay matches each pipe read with a poll on the same descriptor in the same thread. In the archived receipt-timer pair the raw trace shows an interrupted first poll in each arm. Its syscall filter omits the restarted return, so the first mask is available only from the supervisor. [Reader](../proof/v3-oblivious-inference/dispatcher_reads.py) · [Buffer proof](../proof/v3-oblivious-inference/read_private_prefix.rs) · [Raw poll replay](../proof/v3-oblivious-inference/check_public_deadlines.py)

In the receipt-gated cover, the addressed decoder's consumer reads the published notification once. Under the forwarding lock it selects the input and expected object by the public bit, checks publication and identity, samples the clock, and invokes the helper. A qualified zero selects the fixed refusal record for both references even if a prepared answer is still in memory. A positive selects the joined slot and the frozen object. The slot-take timestamp enters the positive report after the consumer joins. CPython opcode tracing of the consumer gives the same instruction offsets for successful delivery, semantic refusal and qualified zero, including zero with an empty slot. The Verus selection proof relates the positive case to the authorized take and the zero case to the dummy at every announced, open-consumer prefix. The upstream sender-exit wait and slot publication still depend on the notification. The opcode check covers the consumer's Python frame; tuple indexing, interpreter internals and OS calls still contribute to elapsed time. [Consumer](../proof/v3-oblivious-inference/addressed_reference.py) · [Selection proof](../proof/v3-oblivious-inference/joined_slot_handoff.rs) · [Execution-path test](../proof/v3-oblivious-inference/test_addressed_zero_exit.py)

The cover notification receiver now confirms the bit and its monotonic receipt timestamp under the same lock on either decision, after the public visibility gate and while it holds the enrolled sender's pidfd. The addressed consumer requires this pair to equal the published receipt. Missing confirmation, a changed bit or a changed timestamp suppresses the decoder call even when a private slot exists. In the confirmed-input theorem, any nonempty prefix collected by the addressed reader comes from the private record registered before cutoff and requires a matching positive confirmation, successful client exit and publication. The modeled reader retains the host metadata at each observed cut. A qualified zero selects the refusal record even if a private answer is present. A live two-process test exercises both bit values and compares the CPython instruction offsets in the notification receive function and the confirmation callback. In the earlier signed receipt-timer captures, each positive role issued a sender-exit read-set wait after the visibility gate, and each zero role proceeded directly to closing the process descriptor. The new confirmation preserves that distinction. [Receiver](../proof/v3-oblivious-inference/checkpoint_observer.py) · [Cover selection](../proof/v3-oblivious-inference/addressed_reference.py) · [Post-cutoff proof](../proof/v3-oblivious-inference/postcut_decode.rs) · [Two-process regression](../proof/v3-oblivious-inference/test_addressed_zero_exit.py)

For a single atomic pipe publication the replay now divides each measured poll interval into time before the result is available and time from availability (or poll entry, whichever is later) to the post-poll clock sample. These durations sum to the observed interval. Every reported endpoint is attainable under the release bracket and that ordering constraint. The subsequent read has its own clock bracket. These measurements include interpreter and scheduling time. [Replay](../proof/v3-oblivious-inference/dispatcher_reads.py) · [Interval proof](../proof/v3-oblivious-inference/receipt_time_profile.rs)

In the admitted fixed-buffer pair, the genuine recipient's first poll interval was 768.744 ms longer. It entered that interval 769.256 ms earlier relative to the public publication target and reached the post-poll sample 0.512 ms earlier relative to that target. Within the first poll, the genuine time from pipe readiness to the sample was 36.824 to 126.008 µs shorter. Both second reads already had bytes available at poll entry. The genuine EOF poll interval was 416.162 µs longer, with 433.369 to 585.748 µs more time before EOF was available and 17.207 to 169.586 µs less time afterward. The two EOF components share the same unknown close time. These figures describe one genuine and one cover epoch. [Fixed-buffer archives](../proof/v3-oblivious-inference/fixed-buffer-recipient-fixture/README.md) · [Archive regression](../proof/v3-oblivious-inference/test_allocation_free_withheld_fixtures.py)

The replay also binds the first poll to the monotonic sample after the last send of each validated public frame. Relative to the publication target, the genuine challenge send finished 14.586 ms earlier than the cover send. By the offer send that difference had grown to 767.996 ms, before either supervisor forwarded the application request. The traced receive of the four-byte offer header took 753.134 ms less time in the genuine run. The final receipt send finished 769.137 ms earlier. From that send sample to first poll entry, the genuine and cover intervals were 0.120 ms and 0.239 ms, respectively. This places most of the observed first-poll duration difference upstream of the request in this pair. It leaves the cause of the challenge-to-offer difference and its distribution open. [Public frame replay](../proof/v3-oblivious-inference/canonical_candidate_replay.py) · [Capture provenance](../proof/v3-oblivious-inference/fixed-buffer-recipient-fixture/README.md)

The preceding admitted receipt-timer pair placed the largest change in a different part of the exchange. Relative to their public targets, the genuine supervisor finished forwarding the second handshake frame 9.460 ms earlier, then finished forwarding the application request 421.443 ms later. The interval between those send samples was therefore 430.903 ms longer in the genuine run. The samples bracket client work, transport and scheduling together. [Earlier signed pair](../proof/v3-oblivious-inference/receipt-visibility-timer-fixture/admitted/pair.json)

The client sets its request-release target to one second after its post-authentication clock sample. Replay checks the successful absolute sleep on the client thread against the final second-flight send and the first request-header receive. In the earlier admitted receipt-timer pair the genuine and cover targets were respectively 1,000.242 ms and 1,000.233 ms after the final second-flight send sample. From the target to the request-forwarding send sample the durations were 434.822 ms and 3.927 ms. In the fixed-buffer admitted pair they were 2.025 ms and 3.615 ms. The sleep argument records the deadline. The traces do not timestamp entry to the sleep, so preparation that ran past the target, a late wake, scheduling and request transport can all contribute to the measured interval. [Native release](../proof/v3-oblivious-inference/request_release.rs) · [Signed frame replay](../proof/v3-oblivious-inference/canonical_candidate_replay.py) · [Timing regression](../proof/v3-oblivious-inference/test_allocation_free_withheld_fixtures.py)

The uniform-decode cover owner reads the private encoder output directly into one 1,053-byte allocation. It compares views of the four-byte tag and the 1,052-byte request in place. Admission requires exactly 1,052 bytes, EOF and successful encoder exit. For arbitrary transferred prefixes, the buffer decision equals the complete-stream decision at EOF and stays unavailable at incomplete cuts. In local traces of the pinned encoder, a 64-byte admitted input and a 65-byte refused input each produced the same read sequence. The first read requested 1,053 bytes and returned 1,052. The EOF read requested one byte at the next address and returned zero. Both signed timing pairs above used the previous owner reader. [Owner](../proof/v3-oblivious-inference/candidate_owner_handoff.py) · [Buffer decision proof](../proof/v3-oblivious-inference/refused_exchange.rs) · [Raw trace checker](../proof/v3-oblivious-inference/check_owner_encoder_trace.py)

New uniform-decode captures use the existing supervisor timer watcher to sample the native request sleep. It records when it first sees the syscall entry prefix and when it first sees the successful return in the enrolled main thread's trace. Replay matches the target, line and prefix length, including same-target interrupted attempts. These monotonic samples upper-bound entry and return. A sample before the target proves the client had finished preparation before release. A sample after the target can also arise from a late watcher. The cover additionally clocks the instant before replying to the owner's admission query; the client must receive that reply before entering the sleep. The signed replay option `--require-request-release-samples` requires matched samples for each included role. Historical captures use the checkpoint timer wait and the first request-header receive as upper bounds.

The timing proof characterizes the joint range of preparation past the public target, time from eligibility to successful sleep return, and time from return to the supervisor's first request-header sample. The durations are nonnegative and sum to the measured time after the target. In a local Linux test with the same watcher, it saw the sleep entry 396.7 ms before the target and the successful return 0.5 ms afterward. That excludes preparation overrun in that execution. With an intentional 200 ms overrun it first saw both events about 201.4 ms after the target, illustrating the uncertainty when the trace observer misses the pending call. [Watcher](../proof/v3-oblivious-inference/dispatcher_trace.py) · [Clock bounds](../proof/v3-oblivious-inference/receipt_time_profile.rs) · [Replay](../proof/v3-oblivious-inference/canonical_candidate_replay.py)

The cover exchange proof now follows the owner encoder's buffered result through the client send, response and addressed reads. If the private socket carries only its 65-byte preload because the encoder supplied no decision, every modeled prefix leaves the post-authentication application transport untouched and delivers zero addressed bytes. This covers a short or overlong encoder response, an unrecognized record and an unsuccessful encoder exit. A complete 1,052-byte semantic refusal supplies a zero decision and can still produce the scheduled authenticated request. The proof assumes ordered socket delivery and the pinned encoder's behavior for recognized records. A socket test exercises short, overlong and failed real child processes with the request cue and ticket already queued. [Exchange proof](../proof/v3-oblivious-inference/refused_exchange.rs) · [Owner socket test](../proof/v3-oblivious-inference/test_candidate_owner_handoff.py)

The uniform-decode cover supervisor now verifies and seals its reference executable before launching the client. Admission and the private model producer use the same immutable image. This removes an executable copy and hash from the interval between the private prompt cue and its admission reply, and avoids reopening the executable path after the public request. In a local trace of the enrolled 11,727,208-byte executable, one seal preceded both encoder executions. A 64-byte input was admitted and a 65-byte input was refused. New capture replay checks the reported descriptor for all four image seals before client launch, checks that the parent keeps it through owner startup, and rejects a second seal in the owner's admission interval. A process regression replaces the source executable after sealing and exercises both admission and record preparation. The earlier signed fixed-encoder captures used the per-query seal. The effect on deployment timing is still unmeasured. [Image setup](../proof/v3-oblivious-inference/session.py) · [Owner handoff](../proof/v3-oblivious-inference/candidate_owner_handoff.py) · [Replacement regression](../proof/v3-oblivious-inference/test_candidate_owner_handoff.py)

The cover client's tokenizer runs on the public preload after sending the prompt cue and before reading the owner's private admission decision. Its work can overlap owner preparation. The replay brackets availability of the one-byte decision between the owner's pre-send sample (or its completed prompt query in historical captures) and the earlier of the post-send sample and the upper bound on client sleep entry. It separates request preparation past the public target into time until the decision was available and time from availability or target, whichever was later, until preparation completed. These durations share one unknown availability instant. The clock proof constructs one timeline for every feasible combination of both durations, wake delay and time to the first request-header sample.

In the signed admitted receipt-timer and fixed-buffer cover captures, the owner sampled its completed send 142.183 ms and 139.761 ms before target. The signed fixed-encoder admitted and refused captures had leads of 139.962 ms and 141.110 ms. Thus the owner's decision was available before target in all four executions. The query-to-post-send interval ranged from 857.114 to 859.292 ms and includes computation, IPC and scheduling. These data leave the client's exact decision-read wait open. [Replay](../proof/v3-oblivious-inference/canonical_candidate_replay.py) · [Clock proof](../proof/v3-oblivious-inference/receipt_time_profile.rs) · [Archive regression](../proof/v3-oblivious-inference/test_allocation_free_withheld_fixtures.py)

In both enrolled uniform-decode client binaries, every normally returning genuine or cover request routine invokes the release wait exactly once. The compiled control-flow check follows descriptor acquisition failure, incomplete prompt reads, and, on cover, a failed cue write or an incomplete decision read. Only completed preparation can reach the checkpoint. Both admitted and semantically refused records reach the same wait site after preparation. Each error site passes the role's deadline slot to the same wait routine. A control that bypasses the wait only on descriptor failure is rejected for each role.

The linked x86-64 libc check follows both ordinary cancellation-wrapper paths to Linux. File reads and writes pass the descriptor, the current buffer address and the remaining length to syscall 0 or 1, respectively. Negative kernel errors return through the same thread-local errno slot that the Rust cursor checks for EINTR. The native release wait passes clock 1, absolute mode and the target pointer to syscall 230. An interrupted, noncancelled wait retries with the same pointer. A blocked private read may still delay entry to the wait, and the kernel controls when either syscall returns. [Role entry and wait paths](../proof/v3-oblivious-inference/check_uniform_exchange_entry.py) · [Linux argument checks](../proof/v3-oblivious-inference/check_dispatch_send.py) · [Rust file cursor](../proof/v3-oblivious-inference/check_preloaded_input.py)

The linked descriptor proof follows the client's Rust clone call through libc to Linux x86-64 syscall 72 with command F_DUPFD_CLOEXEC and lower bound 3. The input path supplies fd 0. The same clone helper takes fd 1 for addressed output. On success Rust stores the returned fd in its success value. Linux errors set errno and return the failure tag, including when Rust first installs the error callbacks. For both enrolled uniform-decode clients, every ordinary input path that acquired a duplicate calls close on that fd exactly once before entering the release wait. A failed acquisition goes directly through the error handling and wait. This uses Linux's descriptor-duplication semantics and excludes process termination and nonreturning calls. [Descriptor check](../proof/v3-oblivious-inference/check_decode_writer.py) · [Lifetime check](../proof/v3-oblivious-inference/check_uniform_exchange_entry.py)

Replay now checks the fixed record, prompt cue and decision together on the descriptor closed before release. It accepts interrupted transfers only when the retried buffer address and demand match the cursor. A local Linux socket test read 3 prompt bytes, retried the remaining 62 after a signal, then retried the one-byte decision after a second signal. The checker also accepted ten historical genuine and cover input traces. A blocked read can still leak elapsed time even when every retry uses the correct cursor. [Replay](../proof/v3-oblivious-inference/canonical_candidate_replay.py) · [Retry controls](../proof/v3-oblivious-inference/test_canonical_candidate_replay.py)

The uniform-decode cover watcher now timestamps the first native attempt to read the decision and the successful one-byte return, including interrupted attempts between them. Replay binds both observations to the cue, descriptor, buffer address and exact line prefixes. An entry observation before the owner's pre-send sample gives a positive lower bound on elapsed time for which the decision was unavailable after the client started reading. Time after both the read and the byte are ready has a separate upper bound. The clock proof gives joint bounds with one common read, availability and completion timeline. A delayed watcher can leave the lower bound at zero.

In a local Linux stream test with an intentionally delayed owner, a signal interrupted the decision read. The watcher saw its first attempt 90.557 ms before the owner started sending and saw its successful return within 3.512 ms of that pre-send sample. This test measures the acquisition interval across retries, including scheduling. Strict replay for new cover captures uses the option `--require-owner-decision-read`. [Watcher](../proof/v3-oblivious-inference/dispatcher_trace.py) · [Replay](../proof/v3-oblivious-inference/canonical_candidate_replay.py) · [Clock proof](../proof/v3-oblivious-inference/receipt_time_profile.rs)

### Native work through the addressed output syscall

For the enrolled x86-64 cover decoder, strict replay of the admitted and refused common-report epochs observes a single complete write on stdout, of three and zero bytes respectively. From two-slot decoder entry through the final exit syscall, both executions follow 46,107,087 user instructions. The joined handoff proof ties the write cursor to the bytes rendered from the selected record. A returned EINTR adds seven instructions and a positive short write adds fourteen before the final transfer. The kernel receives the authorized byte count. A stopped recipient can still observe different times for publication and EOF. The complete-view deployment bound therefore still requires evidence for the joint timing law. [Native paths](../proof/v3-oblivious-inference/check_addressed_exit.py) · [Joined proof](../proof/v3-oblivious-inference/postcut_decode.rs) · [Admitted trace](../proof/v3-oblivious-inference/common-sidecar-report-fixture/admitted/writer-cost.json) · [Refused trace](../proof/v3-oblivious-inference/common-sidecar-report-fixture/refused/writer-cost.json)

The protected decoder can also die after a write copies bytes into its pipe but before userspace receives the return value. Every modeled stopped prefix accounts for bytes already acknowledged plus the outstanding kernel copy. Under the whole-demand write contract, a fresh closed pipe supplies either the full authorized body or an empty body to the staging reads. For a qualified positive receipt and a successful public write, the stage can release the full accepted body even after the decoder dies. A zero receipt prevents release of nonempty staged bytes. The Linux control exercises both receipt values after killing a decoder held at syscall exit. [Stopped write and read proof](../proof/v3-oblivious-inference/checked_slot_reads.rs) · [Final staging proof](../proof/v3-oblivious-inference/staged_source.rs) · [Kernel control](../proof/v3-oblivious-inference/check_addressed_exit.py)

In the uniform-decode cover supervisor, the addressed decoder executable now joins the encoder, owner reference and admission helper in prelaunch setup. The supervisor copies the 2,976,376-byte decoder to a memfd, seals it against changes and checks its enrolled digest before starting the client. After the request it launches the decoder through that retained descriptor. A Linux control executes both an admitted and a refused record with the original executable path unavailable. Strict replay with `--require-presealed-sidecar` checks the prelaunch seal, the decoder child's inherited descriptor and the absence of a seal in the reported launch thread. Moving this fixed work removes an executable copy and hash from the request interval. It gives no numerical bound on a process launch or on the private output write. [Supervisor](../proof/v3-oblivious-inference/session.py) · [Executable and trace checks](../proof/v3-oblivious-inference/addressed_reference.py) · [Linux control](../proof/v3-oblivious-inference/check_addressed_exit.py)

The admitted and refused common-refusal pairs now use the same client digest in both roles. The internal genuine writer still distinguishes an authorized empty answer from a nonempty one. Its compiled writer executes 32 direct instructions for the empty answer and 48 for the admitted fixture's single complete three-byte write. A refused release instead leaves stdout unopened and writes a 29-byte diagnostic to stderr. The cover supervisor also indexes a pair of record references by the receipt bit. Its native decoder then writes the authorized byte count with one complete syscall in each capture. The declared receipt and addressed output explain which data may be released. A full deployment proof must also account for when an observer can see bytes or EOF for the same private result in each role.

In the admitted pair, both recipients received `2 +`. Relative to the public cutoff, the cover publication upper bound preceded the genuine lower bound by 48,084 ns. Relative to receipt, the two traces admit a common publication and final-close schedule. The refused traces admit a common final close under both origins. These four epochs establish properties of their observed brackets. The unconditional full-application advantage bound remains 1. [Paired raw evidence and replay](../proof/v3-oblivious-inference/common-refusal-pair-fixture/README.md)

A fifth epoch exercised the prelaunch decoder seal on the admitted cover. Strict replay checks fd 7 in the supervisor and the decoder. Against the same genuine epoch, the cutoff-relative publication brackets now overlap. The receipt-relative brackets are disjoint by 62,759 ns. All three admitted executions returned the same three bytes. The captures show why a bound measured from just one clock origin cannot establish the joint observation bound. [Presealed cover evidence](../proof/v3-oblivious-inference/common-refusal-pair-fixture/README.md#admitted-cover-with-the-decoder-sealed-before-client-launch)

The common-refusal cover can move record selection into the addressed decoder. Build the alternative helper with `build_addressed_exit.sh STAGE DEST --receipt-gate` and pass the resulting `v3-addressed-gate` as the addressed exit helper. Under the ticket lock the supervisor freezes a 16-byte source for either receipt, using the canonical dummy before any preparation. After the qualified sender exit it sends one 17-byte frame containing the receipt and that snapshot. The decoder and its input pipe are inside the protected recipient boundary, including when the frozen source contains a valid answer under a zero receipt. A positive gate requires the frozen object's identity to match the prepared record. The helper reads both eight-byte halves at fixed offsets and writes both halves of the effective record. Exactly one selects the frozen bytes. Every other receipt byte selects the canonical refusal. On a complete input the selector itself executes 19 x86 instructions, followed by 23 instructions through the call into the checked decoder. The source proof relates this operation to the prior slot rule for either receipt, including absence of a snapshot. [Native gate](../proof/v3-oblivious-inference/check_sidecar_gate.py) · [Handoff proof](../proof/v3-oblivious-inference/joined_slot_handoff.rs)

The gate proof also follows an incomplete input frame. Under the ordered-stream contract, fewer than 17 bytes leave the gate pending or failed, with zero addressed bytes at every modeled read prefix. On completion, the selected record equals the result of the checked slot publication and take. A nonempty read requires a confirmed positive receipt, a readable sender pidfd, successful sender status and the frozen source. The Linux check holds open a pipe at each of the 16 interior splits for both receipt values and observes the decoder blocked on stdin before completing it. It also exercises a zero receipt with a valid nonempty frozen answer through a live authenticated sender and decoder. [Stopped-prefix proof](../proof/v3-oblivious-inference/postcut_decode.rs) · [Linux controls](../proof/v3-oblivious-inference/check_sidecar_gate.py)

Fresh common-refusal builds include the native receipt gate, and the cover launcher enrolls it when using the adjacent helper on the receipt-gated path. In two new non-debug cover epochs the helper read 17 bytes in each case. The admitted epoch returned the same three bytes as its genuine counterpart, and the refused pair delivered zero bytes. Both pairs admit a common final close separately under each clock origin. The admitted pair also admits a common publication at 399,564,335 ns from receipt and, separately, at 500,488,990 ns from cutoff. These are feasible points inside observed brackets. The deployment probability of a distinguishable stopped view remains open. [Raw captures and paired replay](../proof/v3-oblivious-inference/native-gate-fixture/README.md#paired-nitro-captures)

One physical publication or close instant per role must account for both clock origins. Across the native-gate pairs, the smallest achievable maximum difference across the two origins is 229,326 ns for admitted publication and close, and 292,034 ns for refused close. The verifier proves that every feasible schedule incurs at least the computed distance and constructs an attaining schedule with publication preceding or coinciding with close. Both numbers concern completed epochs and observed receipt instants. Receipt time is permitted leakage in this game. A timer using the later of a cutoff-relative floor and a receipt-relative delay can fit publication and close in all four current executions with constants shared across roles. Adding the earlier cover versions makes that family infeasible for publication. Bounding the joint law for the current deployment and an adaptive stop remains open. [Two-origin comparison](../proof/v3-oblivious-inference/native-gate-fixture/README.md#comparing-both-clock-origins-together)

For the four native receipt-gate executions, an optimal receipt-aware timer covers every feasible publication cut within 279,796 ns and every feasible final close within 1,406,679 ns of its prediction. The stopped-game theorem carries these radii into the existing joint advantage proof, checking only reached operations. A probe inside an uncertainty interval can still receive credit if its reply is invariant across the allowed pipe phases. Matching public observations, other addressed deliveries, and the deployment probability of the credited paths remain separate obligations. [Covering radii and adaptive probes](../proof/v3-oblivious-inference/native-gate-fixture/README.md#timing-uncertainty-at-an-adaptive-stop)

A fresh admitted cover on the same enrolled build delivered the expected three bytes. With the four training epochs' timers frozen before launch, every possible publication instant in its measured bracket is covered. The final-close bracket partly overlaps the predicted band and extends 77,675 ns beyond it. This leaves the actual close undecided and demonstrates why the earlier covering radii alone cannot certify later runs. [Held-out capture and evaluation](../proof/v3-oblivious-inference/native-gate-fixture/README.md#fresh-admitted-cover-with-the-timers-held-fixed)

The common-refusal cover launcher now accepts a raw private prompt by reading up to 65 bytes and freezing the padded 65-byte record in the launcher's private tmpfs file before starting the measured host. The container receives that file through its read-only private-input mount and the owner uses the existing fixed-file protocol. The source proof equates the bounded scratch copy to framing the whole raw prompt, including every partial transfer of the resulting record. A raw file's length is still visible to the trusted preparer and to an observer that can inspect that setup. End-to-end fixed-width input requires the caller to supply the existing fixed record from the protected input boundary. [Launcher](../proof/v3-oblivious-inference/session.py) · [Framing proof](../proof/v3-oblivious-inference/public_notification_path.rs)

With the sealed native receipt gate, the direct cover supervisor now starts the decoder before its first worker thread and before the enrolled client. The decoder waits on a dedicated input pipe. Request forwarding still starts private model preparation and the consumer. A stop before any request causes teardown to reap the waiting child. Strict replay with `--require-prelaunched-sidecar` checks the decoder and client process births in the same supervisor trace, the child's retained executable descriptor, and the launch and forwarding timestamps. For equally sampled reads under the ordered-stream contract, starting the decoder early preserves the entire modeled pipe reply history, including stops before a complete frame. Moving the process birth changes the public process history, which remains an obligation of the full simulator. [Supervisor and replay](../proof/v3-oblivious-inference/addressed_reference.py) · [Stopped-frame equivalence](../proof/v3-oblivious-inference/postcut_decode.rs)

A non-debug admitted cover using the raw prompt interface read one 65-byte record followed by EOF and delivered the expected three bytes. In a separate refused cover, the decoder started 1.683 seconds before request forwarding. Its fork preceded creation of the recipient pipe whose writer and retirement guard the replay identifies. The decoder therefore inherited neither end of that pipe. These observations constrain input framing and descriptor ownership in the captured epochs. The shared law for process history, publication, close, and adaptive recipient observations is still open. [Capture provenance and replay](../proof/v3-oblivious-inference/native-gate-fixture/README.md#moving-input-framing-and-decoder-launch-before-the-request)

The common-refusal build also produces a genuine client for a private 17-byte handoff. After the two joins it copies the fixed authenticated body, selects the refusal sentinel when readiness, status, or body width disallows release, and writes the gate byte and all 16 record bytes to an inherited pipe. For every represented response the executable proof shows that a partial frame yields no record and that decoding a complete frame preserves the previous authorized result, including an authorized empty answer. A negative control that retains private bytes behind a disabled gate fails verification. The compiled producer takes 28 direct instructions through its call to write the 17 bytes, with the fixed-body copy and mask selector checked separately. Kernel scheduling, retries and decoder completion are outside that count. Linux tests send 18 combinations of response and readiness through a real pipe to the enrolled gate and compare both its exit status and its output with the original genuine decoder. The signed common-refusal captures use the earlier client. [Framed producer](../proof/v3-oblivious-inference/genuine_frame.rs) · [Compiled path](../proof/v3-oblivious-inference/check_genuine_frame.py) · [Prefix proof](../proof/v3-oblivious-inference/postcut_decode.rs)

The `framed-recipient-v1` supervisor runs the same sealed receipt gate as a separate private process in the genuine role. It starts the process before the request wake worker, passes its private input pipe to the genuine client, and uses the decoder output as the source for the existing receipt-gated publication timer. On a completed private handoff the producer exits successfully for either decision. The decoder retains the distinction between a successful empty answer and refusal. Capture records both statuses. Replay checks the successful authentication and role-selection path into the compiled producer, the returned response and readiness arguments, the frame write, the decoder read and exit, and the public pipe lifetime. Host scheduling, early failures and enrollment through teardown still enter the deployment bound. [Supervisor](../proof/v3-oblivious-inference/session.py) · [Decoder and trace binding](../proof/v3-oblivious-inference/genuine_frame_decoder.py)

The framed producer now composes with the stopped recipient model at every prefix of its 17-byte write. For any reference that renders the same available bytes, replaying the same sequence of control events, copy counts, close events, probes, kernel returns and public metadata produces the same complete reader state. The proof allows different token records for the same text. It also covers absent input, refusal and an authorized empty answer when each supplies an empty body. Replacing byte equality with length equality fails on a read. Actual process status and timing remain visible through the supplied events, so applying the equivalence to the deployment still requires a joint law for those events. [Frame composition](../proof/v3-oblivious-inference/postcut_decode.rs) · [Reader equivalence](../proof/v3-oblivious-inference/checked_slot_reads.rs)

The `framed-recipient-v2` candidate gives both ordinary sender completions exit status zero, including when the receipt is zero. The sealed decoder retains its authorized output and status rules. The cover's validated ticket, successful latch and joined worker results precede its ordinary return. In the handoff model changing a later sender failure status to success after a qualified zero leaves the slot state equal for any continuation. The genuine staged writer waits for both a matching receipt and successful exit of its enrolled child, even if the private frame and decoder EOF arrive earlier. At every prefix in the joined staged model, a nonempty successful publication requires an earlier successful sender exit. Wiring this observer into the supervisor adds the enrolled child, its wait result and its exclusive ownership to the deployment assumptions. Early process failure, kernel waits and the joint timing law still require a deployment argument. [Compiled sender check](../proof/v3-oblivious-inference/check_genuine_frame.py) · [Slot proof](../proof/v3-oblivious-inference/joined_slot_handoff.rs) · [Staged proof](../proof/v3-oblivious-inference/staged_receipt_gate.rs)

The joined writer proof now tracks the stage descriptor and the independent retirement guard. At any modeled stop before successful sender exit, no nonempty write has succeeded. An ordinary positive-capacity read can report EOF at such a stop only if the stage aborted, the guard retired or was dropped, and every additional write reference is gone. Before the public retirement target this also requires guard teardown. This identifies a visible exceptional outcome even when both roles produce the same ordinary sender status. [Descriptor and EOF proof](../proof/v3-oblivious-inference/staged_receipt_gate.rs) · [Cancellation test](../proof/v3-oblivious-inference/test_staged_dispatch.py)

On orderly teardown the joined profile now keeps the guard worker on its original absolute timer in both roles. A failed or cancelled stage still closes its payload writer immediately. After successful guard enrollment, with the supervisor and timer functioning, the recipient cannot see EOF before the public retirement deadline. At a stop before both publication eligibility and retirement it receives exactly the open, empty pipe response for its probe and kernel return, including after orderly cancellation. This can delay the return of an aborted request until one second after the public cutoff. Fatal process loss, failed timer operations, and events before guard enrollment remain separate outcomes. [Proof](../proof/v3-oblivious-inference/staged_receipt_gate.rs) · [Guard lifetime](../proof/v3-oblivious-inference/writer_retirement.py) · [Both-role abort test](../proof/v3-oblivious-inference/test_staged_dispatch.py)

For an adaptive recipient that stops before guard retirement, the model now reproduces its entire read, count and poll transcript with an empty, open pipe whenever each sampled cut is before gate eligibility, has a qualified zero receipt, or has an empty body. This includes stops after receipt visibility on refusals. The responder consumes the supplied public metadata and kernel return for each probe. It uses no token record, private answer or abort flag. Equality requires those external inputs to agree along the reached history and the enrolled descriptors to match their modeled close events. Producing the external inputs jointly with the host trace, and handling later stops, remain deployment obligations. [Stopped-prefix proof](../proof/v3-oblivious-inference/staged_receipt_gate.rs)

The `framed-recipient-v3` supervisor creates the public addressed pipe after the sealed decoder and the enrolled sender have both forked. It uses the same joined client binary as v2. With independent descriptor tables, neither process can inherit a writer or guard for a pipe created after its birth. Replay checks both raw process births before the particular `pipe2` used by the staged write and guard duplicate. The child-table proof allows internal copies, rebinding away from this pipe, and closes. A later external transfer into the table is a separate premise, as are helper processes forked after pipe creation. [Supervisor](../proof/v3-oblivious-inference/session.py) · [Fork replay](../proof/v3-oblivious-inference/check_public_deadlines.py) · [Reference proof](../proof/v3-oblivious-inference/staged_receipt_gate.rs)

For a withheld body, a responder that models only the public guard release can continue past retirement. If the supplied guard state, public metadata and syscall result match, the exact first possible transcript disagreement is a closure-sensitive poll or positive-capacity read after the guard released while the payload writer or another write reference still survives. The theorem follows the recipient’s original adaptive stopping rule through EOF, including pending calls and errors. The new postfork paired replay also brackets how long final pipe close could follow guard release and the later of both enrolled releases. Neither a guard-release distribution nor an exclusive file table follows from one measured interval. [Stopped guard comparison](../proof/v3-oblivious-inference/staged_receipt_gate.rs) · [Measured close brackets](../proof/v3-oblivious-inference/pipe_probe_windows.py)

The cover's admission and preparation helpers can fork after the addressed pipe exists. For a completed postfork replay, the checker binds both helpers to their launching supervisor threads, checks their inherited code and checkpoint descriptors, and checks their successful output, exit and death signals. The trusted supervisor samples an upper bound on each exit after waiting for the child. When the later upper bound precedes guard close, neither child's descriptor table can keep the pipe open at that close. A later upper bound leaves the order uncertain. References transferred to other holders still require an ownership argument. [Helper exit check](../proof/v3-oblivious-inference/check_owner_helper_exit.py)

The withheld-output bound now uses one online guard simulator across the finite environment cases. At a reached probe its inputs are the public prefix, its independent coin, and the permitted receipt bit and timestamp once available. For every adaptive pipe reader and test, the distinguishing advantage is at most the sum of two quantities: the probability left unpaired or uncertified, and the paired probability of reaching a closure-sensitive probe that exposes a surviving writer. This counts the environment's retained private state in the tested view. Applying the bound still requires a causal law for the deployment’s public inputs and numerical control of those two probabilities. [Finite coupling proof](../proof/v3-oblivious-inference/withheld_guard_law.rs)

The pinned genuine frame writer's `File::write_all` callee is checked down to the Linux write syscall. On the ordinary cancellable multithreaded path, it executes 68 user instructions through the first syscall and 117 through a complete return. A positive short transfer adds 92, a returned EINTR adds 127, and an errno-table installation on that retry adds eight. Three other noncancelling library paths finish in 86, 88 or 90 instructions. The byte values in the fixed frame do not choose these paths. The ordinary syscall trace alone does not identify the libc thread state, kernel work, a transparent restart or a signal handler's cost. [Native callee check](../proof/v3-oblivious-inference/check_genuine_frame.py)

The optional `framed-recipient-v4` client writes its authenticated 17-byte private frame with a direct x86-64 Linux syscall loop. Its normal callee executes three user instructions through the first syscall and seven through complete return, independently of libc cancellation state. EINTR adds six instructions and an ordinary positive short transfer adds twelve. The caller and the sealed recipient decoder are separate audited regions. Kernel work and signal delivery remain observable outside this instruction count. [Direct writer](../proof/v3-oblivious-inference/direct_frame.rs) · [Native audit](../proof/v3-oblivious-inference/check_direct_frame_write.py)

The trusted client observer can also connect to a configured upstream TCP relay. This makes it possible to keep the plaintext recipient pipe and supervisor on a separately trusted client kernel. The Nitro offer authenticates the service. The observer's configured destination and actual socket endpoints document the local connection. Evidence establishing who controls that client kernel must come from the deployment. The single-host replay rejects the standalone provenance record, and client-only replay checks the signed offer and local pipe without importing service-host clocks. [Standalone observer and replay](../proof/v3-oblivious-inference/trusted-client-observer.md)

The public guard proposal is now expressed through the original joint ideal-world interface. The simulator proposes from the preceding public history, current host action and independent coin. The private functionality selects the proposal using the permitted receipt release and supplies the addressed bytes. With explicit kernel evidence for each reached round, the theorem covers a host-only stop between recipient probes, wrong-address operations, partial admitted reads, withheld output, counts and hangup. A read requires agreement on the returned slice. The theorem does not require equality of unread private suffixes. The joint test bound still needs a deployment distribution for the uncovered rounds, including public host actions, metadata and failures. [Joint ideal simulator and bound](../proof/v3-oblivious-inference/withheld_guard_joint.rs)
