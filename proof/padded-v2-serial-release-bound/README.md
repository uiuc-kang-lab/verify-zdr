# Replay a conditional bound for the selected serial V2 release

The checker joins the selected serial profile and strict adaptive-host proof
receipt to one independently reviewed selection. It verifies the original host
law and the evidence for each positive-weight tape, including both exterior
marginals and both original uncovered packet weights. It reuses the existing
worker and branch calculator for each tape.
[Serial host-tape theorem](../padded-v2-serial-direct-host-mixture/README.md) ·
[Conditional worker and branch arithmetic](../padded-v2-release-pricing/README.md)

The manifest uses format `fv-zdr/padded-v2-serial-release-bound/v1` and has
these fields in addition to `format`.

| Field | Selected input |
| --- | --- |
| `profile_sha256` | Exact serial profile receipt in this checkout |
| `proof_sha256` | Exact strict replay receipt for the selected host-tape theorem |
| `proof_mode` | `early_terminal` for terminal coverage, or `optional_ticket` for the optional-reply theorem. The default is `direct_return`. |
| `qualification_sha256` | Independently reviewed evidence for the deployed release |
| `qualification_mode` | Select `signed_review` to replay a reviewer endorsement of the full optional-ticket qualification inputs. |
| `serial_witness_sha256` | Optional request to replay the signed native route evidence |
| `host_law_sha256` | Original ordered tape law with format `fv-zdr/padded-v2-original-host-tapes/v1` and `tapes` rows of `tape_sha256` and natural integer `weight` |
| `execution_law_transfer` | Optional signed deployment-to-model mismatch ceilings for both arms, with a protected qualification digest and optional finite conditional kernel tables. Requires `all_policy_bound`. |
| `host_law_intervals` | Optional signed simultaneous bounds on the common deployment tape probabilities, including unreviewed tape mass. Requires `all_policy_bound`. |
| `population_audit_sha256` | Optional original packet population used to rebuild both arm attachments and the uncovered charges |
| `cut_binding_audit` | Set to true with the population audit to check each covered cut's exact original attachment and proof scope |
| `compact_branch_audit` | Set to true to check the supplied conditional marginals and exterior reserves for both arms |
| `host_policy_sha256` | Optional independently reviewed public-view replay of the original host. It enables compact branch auditing. |
| `all_action_support_sha256` | Optional signed exact public action sets for compact exterior credit across all authorized actions. Requires optional-ticket mode and `host_policy_sha256`. |
| `root_assignment_sha256` | Optional signed authority for the original exterior root state pairs. Requires optional-ticket mode, `population_audit_sha256` and `host_policy_sha256`. |
| `same_row_ballots_sha256` | Optional signed original paired final ballots for direct packet pricing. Requires optional-ticket mode, the original singleton population and `host_policy_sha256`. |
| `all_terminal_tests` | Set to true to apply the selected policy's full-journal packet ceiling to the complete application across terminal tests. Requires signed release review, the singleton journal/ballot selection, and the tape-by-tape qualifications or full charges described below. |
| `all_policy_bound` | Set to true for the conditional full bound over every lawful policy on the original tape support. Requires signed review, the same-row ballot route, and signed all-action, root and timing audits. |
| `timing_assignment_sha256` | Optional independently selected observer, source and signed original-ticket timing assignment. Requires optional-ticket mode and `host_policy_sha256`. |
| `tester_cost_qualification_sha256` | Optional signed tester cost assignment for `early_terminal` or `optional_ticket`, with an original singleton roster and `host_policy_sha256`. |
| `shared` | `workload_sha256`, `roster_sha256`, `roster_mass`, original number of `workers`, and shared machine `fuel` |
| `price_requests` | Object assigning a pricing request SHA-256 to every positive-weight tape digest |
| `target` | Independently selected exact acceptance-gap threshold |

Put each selected tape, law, pricing request, and attachment in the evidence
directory under its exact SHA-256 without an extension. The selection binds the
association between each original tape and its conditioned request. Repeated
entries for the same tape retain their individual original weights and share
one price. Zero-weight entries retain their place in the original law.
Each conditional request follows the existing pricing format and supplies an
explicit `partial_packet` entry for each arm, including when its certified
uncovered weight is zero.
[Per-tape pricing format](../padded-v2-release-pricing/README.md#inputs-and-replay)

The optional population audit uses format
`fv-zdr/padded-v2-original-packet-population/v1`. It contains the selected
`roster_sha256` and the ordered `rows` of `row_sha256` and `weight`.
In this mode each `partial_packet` attachment uses format
`fv-zdr/padded-v2-original-packet-attachment/v1` and records
`orientation`, `host_tape_sha256`, `population_sha256`, `copies`, and
`kernels`. The kernels map each row digest to its ordered atom list. An
atom has `attachment_sha256`, its conditional `weight`, its root
`reserve`, and a `cut_certificate_sha256` that is null for an uncovered
atom. Put the row, atom, and certificate bytes in the same evidence directory.
Replay checks that every positive original row has exactly the selected
number of conditional copies. It multiplies the original and conditional
weights, preserves duplicates and zeros, and compares the exact ordered
roots and uncovered sum with the numerical request. Native validity of the
cut certificates remains a qualification input.
[Original weighted attachment theorem](../padded-partial-packet-realization/README.md)

With `cut_binding_audit`, each non-null certificate uses format
`fv-zdr/padded-v2-original-packet-cut-binding/v1`. It binds the selected
`profile_sha256`, `proof_sha256` and integer `fuel`, plus its original
`orientation`, `host_tape_sha256`, `population_sha256`,
`packet_row_sha256`, `attachment_sha256` and `typed_cut_sha256`.
Replay requires the exact typed cut bytes in the evidence directory and
rejects a certificate from a different row, tape, experiment arm or proof.

A binding may also name `native_replay_sha256`. The digest selects a
`fv-zdr/padded-v2-native-typed-cut-replay/v1` record with `kind`,
`route_witness_sha256`, `current_request`, `current_lane` and
`scope_signature_sha256`. It replays the selected signed VSOCK-guarded
stop as a `returned_response`, `terminal_receive` or `pending_receive`
and checks that the canonical typed output matches `typed_cut_sha256`.
The selected route observer signs the exact attachment context, route,
request, lane and typed digest. A pending receive also requires
`response_frame_sha256`, `timing_evidence_sha256`, `timing_signature_sha256`
and `expected_timing_source_sha256` in the replay record and endorsement.
The timing signature covers the original syscall entry and pending sample
on the same socket and observation clock. Callback admission alone
supplies no pending observation.

For a committed receive inside the public four-byte response header, use
`fv-zdr/padded-v2-native-header-cut-replay/v1` and kind `returned_response`.
The observer signs the same binding statement with the additional field
`replay_format` set to that format. Use the typed header observation digest
from the protected timing package as `typed_cut_sha256`. Replay checks the
ordinary signed stop, current cursor, and header bytes. A verified occurrence
contributes its original row weight times its conditional attachment weight
to the returned-response count. A header observed on hardware still needs
the signed association with that original row and arm before it can count.
[Measured header package](../padded-native-v2-header-return/README.md#fresh-capture-with-signed-readiness-and-retirement)

The audit reports how much of the original attachment weight each replay
supports. Every occurrence keeps its roster weight times its conditional
weight. A repeated atom earns native credit only on occurrences that name
the replayed certificate. A zero-weight occurrence still has its signature
checked. For each arm and tape, `native_cut_weights` partitions the total
into native-replayed, typed-only and absent certificate weight.

If the original conditional law assigns one designated cut to each unit
and the native labels match it, the weight of any one cut kind is between
its replayed weight and that weight plus the entire unreplayed residual.
`native_cut_kind_rate_intervals` reports those bounds for the original
host tape mixture. It normalizes by each arm and tape's own attachment
total before averaging. The categories describe protected evidence for an
addressed cut and add no host disclosure.

A reviewed arm law may include `native_cut_kind_rates`. Supply exact
probabilities summing to one for `returned_response`, `terminal_receive`,
`pending_receive` and `other`. The last category covers all remaining
designated outcomes. Replay rejects an asserted rate outside the
corresponding interval on that tape. Passing this check establishes
compatibility with the replayed weight. Establishing the original law,
visibility and coverage of later actions still requires independent
evidence. [Weighted native-cut theorem](../padded-v2-native-cut-weight/README.md)

The independent release review selects the authorities and sources
through the pinned manifest and its evidence digests. Typed replay
authenticates the selected projection. Qualification still supplies the
deployment correspondence, exact conditional laws, and visibility and
matching claims for the two arms. [Signed pending cuts](../padded-native-v2-signed-pending-cut/README.md)

With `compact_branch_audit`, each outer evidence file uses format
`fv-zdr/padded-v2-compact-branch-audit/v1`. It binds `orientation`,
`host_tape_sha256`, `history_sha256`, `width`, `depth`, `nodes`, and
`roots`. Nodes have a remaining `depth`, the original
`left_state_sha256` and `right_state_sha256`, a shared `history_sha256`,
and `actions` keyed by action digest. Each action supplies:

- Ordered `left` and `right` outcome tables with `successor_sha256`,
  `reply_sha256`, and original `weight`. An absence has a null reply.
  In optional-ticket mode every positive absent ticket keeps the original
  state used by its absent-result ballot.
- Ordered `joint` rows with original `left` and `right` table indices,
  `weight`, and a `continuation` node index or null. A positive credit
  needs the same complete reply, both original successors, and the
  exact next history. The checker computes the next history commitment
  from the original history, action and complete reply digests.

Each root supplies its `attachment_sha256`, original `weight` and
`node` index or null. When both audits are selected the root identities
must match the ordered packet attachment as well as its weights. Put the
original history, state, action, full reply, and attachment bytes in the
same evidence directory. Replay validates both normalized marginals by
integer cross-products before crediting continuations. It computes each
node's conservative reserve from the smallest supplied action credit.
Absences and unresolved continuations earn zero. Qualification supplies
the genuine conditional tables, complete allowed actions and supported
state pairs represented by those digests.
[Marginal and branch theorem](../padded-audited-compact-branch/README.md)

Optional-ticket pricing uses the compact branch audit. A complete reply
earns continuation credit only when each original arm has one positive-weight
successor for that reply. The original optional pairing maximizes the mass of
matching complete replies. With those fixed successors it supplies at least
the audited matched joint weight, regardless of how its unused tickets pair.
Multiple successors can remain in the original tables with their full weights
and zero continuation credit.
[Original optional pairing](../response-token-budget/paired_law.rs) ·
[Verified compact credit](../padded-v2-optional-pair-credit/README.md)

With `host_policy_sha256`, the selected file has format
`fv-zdr/padded-v2-original-host-policy-replay/v1` and fields
`host_law_sha256`, `policy_sha256`, `terminal_test_sha256`,
`initial_public_history_sha256`, `public_replies`, and `choices`.
The `public_replies` object maps each complete reply digest to its
authorized public projection. `choices` maps each positive-weight
original tape to a table of public history digests and original action
digests. A null action records an explicitly qualified host stop.

Each compact branch node also supplies `public_history_sha256`. Replay
checks it separately from the complete history and advances it with the
projected public reply. It uses the same public-view choice table in both
arms, including when distinct complete replies have the same public view.
A qualified stop keeps the full remaining branch volume. An absent
choice or missing selected action earns zero continuation credit.
Qualification establishes that the supplied implementation, test,
projections and choices represent the original policy and its tape.
[Verified selected-action bound](../padded-v2-optional-action-minimum/README.md)

### Complete public action sets

The `all_action_support_sha256` selection uses format
`fv-zdr/padded-v2-legal-action-support-selection/v1` with `statement_sha256`,
`signature_sha256` and `observer_key_sha256`. The signed statement uses
`fv-zdr/padded-v2-legal-action-support/v1` with `context` and `actions`.
The context is the same profile, proof, law, public-policy, workload, roster
and population scope as the timing assignment. `actions` maps each covered
public history digest to its exact list of allowed action digests. Include
the corresponding action bytes in the evidence directory.

For a covered positive-depth node, the checker requires exactly the listed
actions and prices the minimum continuation credit across them. The
registry applies to both arms and to all full histories with the same
authorized public view. An uncovered view contributes zero continuation
credit. The same minimum applies when the recorded policy happens to stop.
When timing assignments are supplied, their signed context also names
`all_action_support_sha256` and their samples must cover each action from
which they supply positive credit.

Qualification establishes completeness of the public action sets and the
conditional laws and timing evidence for every covered action. The
all-action minimum applies to the exterior reserve. Packet coverage,
primitive and tester costs, and the aggregate release claim retain their
separate policy and deployment premises. The primitive-priced application
theorem applies one normalized bound across lawful policies when its
original per-policy packet and cost premises hold. The receipt pins this
theorem alongside the graph certificate for that route.
[Certified graph for every lawful host](../padded-v2-all-policy-action-certification/README.md) ·
[Verified all-action and selected-action bounds](../padded-v2-optional-action-minimum/README.md) ·
[Application composition across qualified host policies](../padded-v2-all-policy-optional-application/README.md)

### Original exterior root authority

The `root_assignment_sha256` descriptor uses
`fv-zdr/padded-v2-root-qualification-selection/v1` with `statement_sha256`,
`signature_sha256` and `observer_key_sha256`. The signed statement
`fv-zdr/padded-v2-original-exterior-roots/v1` has `context` and `branches`.
Use the timing assignment context, including the action support digest
when selected. `branches` maps the exact branch digests to objects with
`attachment_law_sha256` and `roots`. The digest and array order preserve the
original roster row and conditional atom positions, including duplicates
and zero weights.

A root can be null or name its `attachment_sha256`, `node`,
`left_state_sha256`, `right_state_sha256`, `history_sha256`,
`public_history_sha256` and `authority_sha256`. Replay checks the entire
initial cut against the ordered attachment and branch. A missing root or
branch assignment gives zero exterior reserve at that root. Put each
authority artifact in the evidence directory. It qualifies the initial
model states for that exact original attachment. Packet coverage has its
own qualification and uncovered charge.

### Signed timing credit

An occurrence-level audit is available using selection format
`fv-zdr/padded-v2-timing-assignment/v2` and signed statement format
`fv-zdr/padded-v2-original-ticket-timing/v2`. It uses the ordered
original ticket and sample arrays below. The action key uses the v2
statement format. A joint edge can retain its original child reserve
only when both indexed occurrences have definite timing for the
credited complete reply and their original successor is supported.
Each uncertified occurrence keeps its weight and loses credit on
incident edges. A definite duplicate can still earn credit.

This calculation checks the normalized marginal weight **at every
original index** on both sides of the coupling. Moving weight between
two duplicates with the same state and reply changes the original law
over occurrences and fails this check. The branch report identifies
this mode with `timing_credit_scope: original_occurrences`.
[Occurrence timing and original reserve proof](../padded-v2-occurrence-timing-coupling/README.md)

The timing selection uses format `fv-zdr/padded-v2-timing-assignment/v1`
with `statement_sha256`, `signature_sha256`, `observer_key_sha256` and
`source_sha256`. The reviewer pins the authorized observer's PEM public key
and original timing source through the independently selected manifest.
The detached SHA-256 signature covers the exact statement bytes. The
statement format is `fv-zdr/padded-v2-original-ticket-timing/v1` with
`context`, `source_sha256` and `actions`. The context contains
`profile_sha256`, `proof_sha256`, `host_law_sha256`, `host_policy_sha256`,
`shared` and `population_audit_sha256` (null when absent).

Each action key is the SHA-256 of the canonical JSON array containing the
statement format, exact compact-branch digest, zero-based node index and
selected action digest. The branch digest binds the arm, tape, histories,
state pair, ordered tickets and weights. The value has `left` and `right`
sample arrays in original ticket order. An unassigned action or null sample
supplies no timing credit for its affected complete replies. A sample has
`clock_sha256`, `observation_sha256`, `sample_ns`, `earliest_ns`, `latest_ns`,
`returned_ns`, `pending_reply_sha256` and `done_reply_sha256`. The last four
fields may be null. Times are unsigned 64-bit nanoseconds on the selected
original observation clock. Include the referenced artifacts in the evidence
directory. The observer attests that the source supports the bracket, the
original return and the complete selected reply for every copy represented by
that ticket's original weight. Split a row if its copies require different
evidence.

The checker derives definite readiness when `latest_ns <= sample_ns`, and
definite unavailability when `sample_ns < earliest_ns`. The return must fit
the bracket and the appropriate complete reply must match. A missing or
uncertain sample for any positive occurrence of a complete reply on either
side gives that reply zero continuation credit. The original ticket weights,
absent ballots and normalized marginals still enter the arithmetic. An
observer endorsement supplies a checked assignment for the arithmetic.
Deployment qualification establishes that the artifacts describe the original
executions and clocks, including any claimed lower bound on return.
[Source-qualified timing theorem](../padded-v2-source-bracket-credit/README.md)

A signed sample can add `native_return_sha256` to replay the guarded native
source directly. Its descriptor uses `fv-zdr/padded-v2-native-original-return-timing/v1`
with `route_witness_sha256`, `current_request` and `current_lane`. Replay
checks the VSOCK-guarded route and exact nominated committed response,
including the original response frame and both route signatures. It
derives the bracket from wrapper entry, wrapper return and the original
sealing sample. It checks the signed sample's clock, observation, times
and complete reply against that reconstruction. This source supplies
definite readiness at its original sample.
[Native return artifact exporter](../padded-v2-native-return-materializer/README.md)

For a receive inside the four-byte public response header, the descriptor
can use `fv-zdr/padded-v2-public-header-return-timing/v1` with the same
selection fields. Replay checks the ordinary signed stop, the current
request and cursor, and the returned slice against the canonical header.
The typed header observation has its own digest. The same action, clock,
timing permissions and complete-reply checks apply to the signed assignment.
[Header proof and hardware replay](../padded-native-v2-header-return/README.md)

For this source, use canonical pricing JSON for these digest-named artifacts.

- The selected action `fv-zdr/padded-v2-packet-receive-action/v1` stores the
  full read `ticket` and the original `signal_hex` as lowercase byte pairs.
- The host reply `fv-zdr/padded-v2-committed-receive-public/v1` stores
  `timing` as the typed `stopped.response` observation and `packet_receive`
  with the exact `ticket`, `cut`, `demand` and `returned`. A return has
  `kind` (`bytes` or `eof`) and `bytes_hex`. This is the digest used in the
  host policy's public projection.
- The complete reply `fv-zdr/padded-v2-committed-receive-reply/v1` stores
  that object as `host` and an empty `environment` list.
- The clock record `fv-zdr/padded-v2-original-native-cut-clock/v1` stores
  `clock` as `original-observer-monotonic-elapsed-ns`, the
  `route_witness_sha256` and the verified `route_statement_sha256`.

The observation digest uses the existing native adapter's canonical output.
The signed assignment supplies the correspondence to the original signal,
authorized timing disclosure, full successor, and each original ticket
occurrence in its experiment. Deployment review establishes those facts and
the original laws. [Committed receive theorem](../padded-v2-serial-direct-receive/README.md)

### Signed tester costs

The cost selection format is `fv-zdr/padded-v2-tester-cost-selection/v1` with
`statement_sha256`, `signature_sha256` and `observer_key_sha256`. The
independent release review selects the authority for the cost claims. Its
detached signature covers a statement of format
`fv-zdr/padded-v2-tester-cost-endorsement/v1` with `time_unit` and `costs`.
`costs` maps each distinct positive-weight original tape to the digest of
its cost record. Each price request uses the same `time_unit` and selects
its own cost record in `limits.evidence_sha256`.

Each record uses `fv-zdr/padded-v2-terminal-singleton-tester-cost/v1` with
`context`, `callbacks` and `roles`. The replay constructs the exact context
from the selected profile, proof, host law and policy, original tape and
terminal test, workload, roster, tester domain, fuel and pricing limits.
It also checks the pinned terminal callback proof. The endorsed
`callbacks` give worst-case prices for `choose`, `receive` and `test`,
including their internal work. Each primitive role has a cap on
`tester_invocations` and aggregate `overhead` costs for `setup`,
`population_sampling`, `focused_challenge`, `local_crypto` and `other`.

For original fuel `F`, replay uses at most `2F` choices, `2F` receives and
one terminal test per invocation. It multiplies this modeled cost by the
role's invocation cap and adds its complete aggregate overhead. It checks
the declared tester limit and each supplied primitive ceiling against those
costs. The receipt reports the derived bounds in the reviewed unit.
Deployment qualification supplies the actual callback and overhead prices,
invocation caps and any conversion to elapsed time.
[Terminal singleton meter](../padded-v2-serial-terminal-tester-work/README.md)

### Direct packet price from original paired ballots

The `same_row_ballots_sha256` descriptor uses
`fv-zdr/padded-v2-same-row-ballot-selection/v1` with `statement_sha256`,
`signature_sha256` and `observer_key_sha256`. The signed statement
`fv-zdr/padded-v2-original-singleton-ballots/v1` has `context` and `tapes`.
Use the timing assignment context, including the action support digest
when selected. The `tapes` object covers the exact positive-weight original
support. Each tape supplies its `price_request_sha256` and a `rows` object
keyed by original roster row digest. Each included row supplies the exact
`real` and `ideal` Boolean final ballots for the same original focused row
and an `authority_sha256` for their qualification.

For a selected finite terminal test, a row may instead name
`real_journal_sha256` and `ideal_journal_sha256` with the same
`authority_sha256`. The selected `terminal_test_sha256` in the host-policy
file then names `fv-zdr/padded-v2-finite-terminal-test/v1`. Its `by_tape`
object maps an original host tape digest to a table of full journal
digests and Boolean results. Each arm's journal record uses
`fv-zdr/padded-v2-original-terminal-journal/v1` with `host_tape_sha256`,
`packet_row_sha256`, `orientation` and `history_sha256`. Replay checks
these identities and evaluates both ballots from the selected test.
A missing journal or test case leaves that row's pair unresolved. The
reviewed authority establishes the exact original terminal executions
and the test's domain. Keep the full journals in the protected evidence
directory with the other private inputs. The modeled-source theorem derives
a ballot from a qualified original right-hand table and its reached guide,
including the original absence ballot. Finite test replay establishes the
result on the supplied journal. Execution scope and guide correspondence
still require qualification.
[Modeled ballot sources](../padded-v2-modeled-ballot-source/README.md)

When the signed row selection supplies original full journals, the replay
also reports `selected_policy_any_test_packet`. For each original host tape
it groups each arm's qualified full-journal digests separately with their
original roster weights. The common weight is the sum, over journal
digests, of the smaller of the two known weights. Subtracting this from
the full original packet mass and dividing by that mass bounds the gap
for every test of this selected policy's full journals. The weighted
result uses the original host-tape distribution. A tape without journal
evidence keeps an upper bound of one.

The per-tape `full_journal_distribution` gives both known masses, the
overlap lower bound and whether both marginal counts are complete.
A signed full journal can contribute even when the selected Boolean
test omits that journal. A supplied trace contributes only when its
original replay reaches the terminal cut. Qualification requires matching
digests to identify equal complete views. Exact distance with complete
counts additionally requires one consistent identity per distinct view.
These are packet bounds for the selected host policy. The all-policy
release decision continues to use its separately qualified evidence.
The separate `selected_policy_selected_test_application` report compares
the original selected-test packet price with the journal-distribution
upper and uses the smaller one for each tape. It keeps both original
exterior and uncovered charges, caps each resulting probability bound
at one, and averages with the original host-tape weights. Applying this
application result uses the release's original qualifications for that
specific policy and test.
With `all_terminal_tests` enabled, the separate
`selected_policy_all_terminal_tests_application` report covers all Boolean
tests of the authorized full journal and host tape for this same policy.
It uses the per-tape journal packet ceiling even if the original Boolean
test has a smaller packet price. A tape with no qualified journal overlap
keeps a packet ceiling of one. The original exterior and uncovered terms
are retained. The calculation clips each tape's total at one before
averaging using the original weights.

For this option the independently signed release review must include
`all_terminal_tests_evidence_sha256` in each positive tape's entry. An explicit JSON
`null` assigns the entire tape a gap upper bound of one and keeps its
original weight. A digest selects a protected document with format
`fv-zdr/padded-v2-full-journal-application-qualification/v1`. Its
`context` contains the selected profile, proof, host law, host policy,
population audit and same-row ballot digests under their manifest field
names, plus `host_tape_sha256`, `price_request_sha256`,
`original_real_law_sha256` and `original_ideal_law_sha256`. Its
`full_view_identity_sha256` binds evidence that matching journal
identities represent equal complete authorized terminal views, including
the ordered private deliveries, timing observations and original tape.

The document's `arms` object has `real` and `ideal` entries. Each names
three protected evidence files.

| Evidence field | Required correspondence on that arm |
| --- | --- |
| `test_independent_execution_law_sha256` | The two transition tables compared by the exterior proof, original setup distribution, policy, callbacks that control execution, and packet attachment remain fixed as the terminal test varies. The existing qualifications identify these with the original executions and costs. |
| `credited_tape_correspondence_sha256` | On each positive licensed packet attachment, the mapped host tape equals the selected setup's host tape. The same guide, channels, cursor and source licenses apply at credited cuts. |
| `terminal_scoring_correspondence_sha256` | For every terminal test, the source vote represents that test on the complete authorized view, including what it receives at a reached absent return. The modeled packet comparison can score a licensed absence on its unchanged journal. This scoring correspondence concerns both sides of the exterior comparison. |

Replay authenticates the review, scope, evidence files and proof receipt.
The reviewer qualifies the semantic claims. Each report keeps the
selected host strategy and execution laws fixed. An environment change
that changes actions or transition laws needs its own qualification.
[All-test application proof](../padded-v2-all-test-journal-application/README.md) ·
[Finite-view distance theorem](../padded-v2-terminal-view-distance/README.md) ·
[Original packet and selected-test application proof](../padded-v2-original-packet-view-distance/README.md)

The same signed `all_terminal_tests_evidence_sha256` can select a
`fv-zdr/padded-v2-full-journal-application-qualification/v2` descriptor.
It keeps the v1 fields and adds a `selected_test_projection_sha256` evidence
pin and a `populations` map. The reviewer qualifies that the original
selected test, including at a stopped or absent return, scores a common
function of the certified complete view. This lets the selected-test
bound used by the installed simulator comparison use the same credit. Each of its `real`
and `ideal` entries contains a `population_sha256` and a `resolved_views`
map from original occurrence digest to complete terminal-view digest.
Unresolved occurrences have no map entry. Both arms use the same view
encoding, including the private deliveries and any information available
to the terminal test at an absent return.

Each pinned population has format `fv-zdr/padded-v2-stopped-view-population/v1`.
Its `context` extends the descriptor context with `orientation` and the
descriptor's `full_view_identity_sha256`. Its `weights` map contains
every original occurrence digest and its nonnegative integer weight.
The reviewer qualifies the population's completeness and weights under
the named original arm law through `realization_sha256`, and endorses
the resolved labels through the signed descriptor. Replay checks the
context, referenced evidence bytes, membership and positive total.
A sample restricted to successful captures cannot establish an original
population by itself.

For each resolved view, replay credits the smaller of the two weight
fractions using the full original denominator in each arm. The complement
of their sum is a separate bound on the entire stopped execution. Replay
takes the smaller of this ceiling and the existing composed ceiling on
that tape, then uses the original host-tape weights. The certificate
records both totals, resolved weights and credited probability in
`partial_stopped_view_bound`. This option has the same selected-policy,
environment and semantic qualification requirements as the signed
all-test report. [Original stopped-mixture theorem](../padded-v2-partial-view-laws/README.md)

A journal can also supply `trace_sha256`. Its
`fv-zdr/padded-v2-original-terminal-trace/v1` record has `context`,
`transition_law_sha256` and ordered `transition_indices`. The context
extends the signed ballot context with `price_request_sha256`,
`host_tape_sha256`, `packet_row_sha256`, `orientation` and
`terminal_test_sha256`. The transition law uses
`fv-zdr/padded-v2-original-terminal-transitions/v1` with that same
`context`, `initial` position and ordered `transitions`.

A position has `state_sha256`, `history_sha256`,
`public_history_sha256` and `remaining_fuel`. Each used transition supplies
`from`, `action_sha256`, `steps`, `kind`, `successor_sha256`,
`reply_sha256` and `authority_sha256`. For `returned`, replay extends
both histories using the original complete reply and its authorized
projection. A qualified `silent_stop` uses a null reply and preserves the
history. Replay also recognizes exact exhaustion or an explicit stop in
the selected policy. A live prefix gives no ballot. Review establishes
that the initial state, transition lengths, original returns and silent
terminal cuts describe the selected original machine and ticket law.
[Exact original terminal-trace proof](../padded-v2-deterministic-terminal-trace/README.md)

With signed complete public action sets, a row can instead supply
`synchronization_sha256` and `authority_sha256`. Its
`fv-zdr/padded-v2-synchronized-original-terminal-tables/v1` record has
`context`, `real_law_sha256` and `ideal_law_sha256`. Use the trace context
without `orientation`; each underlying law adds its own orientation.
The laws represent the two original deterministic modeled transitions for
this exact row. Replay walks the reachable state pairs, checks every
qualified action at the common public view, and checks the original test
at every possible stop. Equal complete histories use the same test input.
For distinct histories, both finite test cases must be available and agree.
Matched silent stops preserve that agreement. A missing action, a mixed
return and silence, or a disagreement leaves the row unresolved at full
original weight. The signed authority supplies completeness and
correspondence for the two original modeled laws and absence ballots.
[Synchronized original ballot proof](../padded-v2-synchronized-ballots/README.md)

When replay includes a synchronization record, it also reports a
`policy_uniform_packet` ceiling for the selected terminal test.
For each tape, the numerator charges the full original weight of every
row without verified synchronization, even when the selected policy's
two terminal ballots agree on that row. The denominator is the
original roster mass. A positive-weight tape with no
synchronization record has ceiling one. Replay reports both the original
tape-weighted mean and the maximum across the original positive support.
These ceilings cover the packet term. The full application bound also
uses the original uncovered and exterior charges.
[Uniform singleton packet theorem](../padded-v2-uniform-singleton-middle/README.md)

An all-policy signed manifest may also request a `packet_sampling_plan`
with `charge_budget`, `false_approval_risk`, and `classifier_sha256`.
To precommit different packet caps, replace `charge_budget` with
`charge_budget_by_tape`, a map from every positive-weight original tape
digest to its exact rational budget. Duplicate occurrences of a tape share
one cap. The signed review binds the complete map before sampling. Joint
approval requires every planned tape to pass, so a single false-approval
risk ceiling applies even when the caps differ.
The classifier must detect a row where **any** lawful host policy can
produce disagreeing original ballots for the fixed tape and test.
Each synchronized row supplies its original weight of passing units.
If the review also binds `lawful_selected_policy_evidence_sha256`,
a qualified disagreement for that policy supplies failing units.
Without that qualification, its weight stays in the residual. Equal
votes for one policy also stay in the residual.

The classifier descriptor has format
`fv-zdr/padded-v2-residual-packet-classifier/v1`. Its `context` binds the
profile, original population audit, host tape law, selected policy, terminal
test and complete action support by their selection digests. Set `predicate`
to `exists_lawful_policy_with_disagreeing_original_ballots`. Supply
`classifier_impl_sha256` and `pass_soundness_sha256` for the implementation
and its qualification for this predicate. The optional lawful policy
witness uses format `fv-zdr/padded-v2-lawful-selected-policy/v1` and binds
the same host law, policy, test and action support. Its `default` is
`stop`. Replay checks every explicit non-Stop choice against the signed
action registry. The reviewed `policy_correspondence_sha256` supplies the
connection between this finite map and the original policy.

For each tape the plan preserves every original roster occurrence and
its weight. Each residual occurrence occupies the half-open range
`[residual_start, residual_start + weight)` in the population to sample.
The checker reports the minimum fresh all-pass sample and the exact false
approval bound under uniform sampling without replacement. The separate
`packet_sampling_application_projection` shows the five-term ceiling if
all the proposed packet budgets hold. It uses the original exterior and
uncovered charges. If a witness already violates a row budget, the
projection identifies the affected tape. Different rows can have
different policy witnesses, so this outcome alone establishes no
application-level distinguishing advantage.

The accompanying `packet_sampling_application_projection_with_audited_exterior`
uses the authorized reserves earned by the signed branches. Both projections
require the predeclared packet budgets to hold. An all-pass campaign records
the audited projection alongside its approval basis and risk. A flagged or
unresolved draw withholds both conditional projections from the campaign.

### Choosing packet budgets for an application target

`packet_sampling_target_frontier` reports the loosest packet cap on each
positive tape that can meet the manifest target with the audited costs
held fixed. Meeting the target on every tape also meets it under any
weighting of those tapes. A weighted-average target alone can permit
more slack on individual tapes.

Let `F` be the sum of the two audited exterior losses and the two uncovered
charges on a tape. Let `q` be its existing all-policy packet ceiling and
`N` its original packet population. For an integer packet cap `J`, the
projected application ceiling is `min(1, F + min(q, J/N))`.

- If the existing ceiling already meets the target, all `N` potentially
  bad packet units fit this calculation and the tape needs zero draws.
- If the target is below one and `F` alone exceeds it, even perfect
  packet agreement cannot meet the target on this tape.
- Otherwise the largest admissible `J` is `floor(N * (target - F))`.
  The residual planner checks the original certified passing and failing
  counts and computes the minimum new all-pass draw count at the signed
  risk. A known failing count above `J` rules out this envelope.

These are planning results. To adopt feasible suggested caps, put each
`packet_budget` into a new `charge_budget_by_tape` map and have the new
manifest reviewed before drawing. The existing campaign keeps its signed
budgets, draw counts, and plan digest.
[Exact integer target theorem](../padded-v2-packet-headroom/README.md)

### Transferring a reviewed model bound to a deployment

A signed all-policy review can compare a deployment to the reference
execution laws used by the model proof. The real comparison covers the
selected deployment. The ideal comparison covers its proposed V2
simulator, which must still operate within V2's authorized observations
at the specified cuts. The transfer changes an execution-law premise
and introduces no additional disclosures.

The schedule form of `execution_law_transfer` has a `qualification_sha256` and `by_tape`.
For every original positive tape digest, supply both `real` and `ideal`.
Each arm has an exact probability `initial_mismatch_upper` and a list of
`round_mismatch_uppers` of length `shared.fuel`, in execution order.
The protected evidence named by the qualification digest must establish
that a coupling has the actual deployment and reference marginals on
that arm, with the same policy and fixed host tape. At every still-matched
history, conditional on the past up to that decision, the next full
observation and related successor must continue matching with probability
at least one minus the specified round allowance. This qualification
covers every legal adaptive action. A silent stop, interruption, timing
difference or private delivery affecting the environment's terminal vote
must be modeled. Stopped paths can be padded by absorbing steps that
preserve their complete record. Agreement on retained paths must imply
agreement on the original terminal test.

For each arm, the probability charged for losing agreement is at most
`1 - (1 - initial) * product(1 - round[i])`. This follows by conditioning
on still-matched prefixes at each cut and allows dependence between
rounds. With zero allowances the transferred bound recovers the reference bound.
The transfer adds both arm charges to the reference tape's
clipped all-policy gap and clips at one before averaging. For example,
an initial allowance of 1/4 and one later allowance of 1/4 on the same
arm give a total charge of 7/16. Zero fuel still charges the initial cut.

`application_bound_with_execution_law_transfer` reports the original
weighted and maximum corrected bounds. With simultaneous host-law
intervals, `application_bound_with_execution_law_transfer_and_host_law_intervals`
maximizes the corrected tape ceilings, including a full charge for
unreviewed tapes. Earlier reference-model projections and sampling plans
retain their own premises. A target comparison for the transferred
deployment uses the corrected report. [Adaptive execution-law transfer](../padded-v2-execution-law-transfer/README.md)

#### Finite conditional kernel evidence

The optional `execution_law_transfer.kernel_tables_sha256` selects a
protected document with format `fv-zdr/padded-v2-execution-kernel-tables/v1`.
Its `reference_selection_sha256` hashes the canonical manifest selection
with `qualification_sha256` and `execution_law_transfer` omitted. Its
`by_tape` covers the same tapes and arms as the schedule. On each arm
`initial` is a map of cases and `rounds` is one such map per fuel unit.
Each case key is the digest of a protected case description identifying
a matched history or state pair and, for a round, the chosen action.

A case either has value null or supplies `deployed` and `modeled` lists
of occurrences with `joint_outcome_sha256` and nonnegative integer
`weight`. Each list must have positive mass. The complete outcome key,
in the common representation justified by the reviewer, must account for
the full return or stop, timing, vote-relevant events and related successor.
The case and outcome bytes must resolve under their named digests. The
checker normalizes the two lists separately, sums duplicate outcomes,
and pairs the common mass on each equal outcome. It charges the remaining
mass. A cut uses its worst case, and an unresolved case or empty inventory
costs one. Understating this cost in the signed schedule fails replay.

`execution_kernel_audit` reports those cut bounds. The separate
`application_bound_with_audited_execution_kernels` uses them directly
and can tighten a conservative schedule. With host-law intervals the
combined field ends in `_and_host_law_intervals`. These bounds additionally
require that the listed cases cover **all** reachable matched pairs and
their legal actions, that positive weighted rows realize both original
conditional laws, and that equal keys justify continued agreement.
Drawing conclusions from selected traces requires separate evidence for
the population and its weights. [Finite kernel coupling](../padded-v2-execution-kernel-overlap/README.md)

#### Reachable execution graph

A release can instead select `execution_law_transfer.kernel_graph_sha256`
with `qualification_sha256`. This route can be used on its own or alongside
a declared schedule. The graph supplies a single initial pair of finite
outcome laws on each tape and arm, then one level per remaining decision
cut. Replay computes exactly which matched nodes are reachable at each
depth from the positive common outcomes, following **every** action in
the signed public registry. It requires precisely those nodes at the next
level. One-sided outcomes receive no continuation credit.

The protected document has format
`fv-zdr/padded-v2-execution-kernel-graph/v1`, the same
`reference_selection_sha256` rule as the kernel tables, and `by_tape`
entries for both arms. Each arm contains:

- `initial`, a `deployed`/`modeled` pair of ordered weighted joint outcome
  lists in the kernel-table format, or null to forgo all initial credit.
- `levels`, a list of length `fuel + 1`. Each entry maps complete outcome
  digests to nodes with `public_history_sha256`, `stopped`, two Boolean
  ballots `deployed_stop_vote` and `modeled_stop_vote`, and `actions`.
- On each live node with fuel remaining, the action map has exactly the
  non-Stop actions registered for that public view. An action value is a
  pair of finite laws or null, which gives that action zero credit.
  Stopped and fuel-exhausted nodes have empty action maps. Every live
  node also permits immediate Stop.

A terminal node earns one unit of credit when the ballots agree and
zero otherwise. At a live node, each action earns the sum of its matched
outcome probabilities times the corresponding children's credit. The
node takes the lowest credit across those actions and Stop. Shared
children are evaluated once at their fuel level, and integer weights
stay compressed throughout the calculation. Replay applies the initial matched probabilities to the resulting root values.
This uses each actual branch's weight and can avoid charging a risky
continuation on branches that already stopped. For example, if half
the initial mass has stopped with equal ballots and only the other half
can reach an action with mismatch 1/4, that arm's charge is at most 1/8.
The local minimum can be conservative when several private nodes share
the same public view.

`execution_kernel_graph_audit` records reachable node counts, retained
credit and mismatch by tape and arm. The application result is
`application_bound_with_execution_kernel_graph`, with an additional
`_and_host_law_intervals` result if selected. The reviewer still qualifies
the initial and conditional laws, complete outcome identities and their
successors, shared public views, terminal ballots and the original action
registry. The graph removes the separate need to enumerate all reachable
history/action cases by hand. [Graph transfer theorem](../padded-v2-execution-kernel-graph/README.md)

**Optional history replay.** `kernel_graph_histories_sha256` in the same
transfer selection binds a protected document of format
`fv-zdr/padded-v2-execution-kernel-histories/v1` to the graph digest
(`kernel_graph_sha256`) and the selected `terminal_test_sha256`.
Each tape and arm in `by_tape` has exactly the graph's list of levels.
At each level the same node keys identify `deployed_history_sha256`,
`modeled_history_sha256`, and an `arrival`. At a root, use
`{"kind":"initial"}` and the policy's initial public view. At later cuts,
use `{"kind":"silent_stop"}` for a stopped node or `{"kind":"returned", ...}`
with `deployed_reply_sha256` and `modeled_reply_sha256`.

Replay checks both ballots on every covered node using the selected
finite terminal test. On every positive shared edge it derives both
successor journals and the public view using the selected reply
projection, action and preceding history. A silent stop preserves the
two journals and the view. Multiple incoming edges must all produce
the same declared destination histories. The initial journals, their
projection to the selected initial view, and the connection between the protected graph and the physical execution remain
qualification premises. [History replay theorem](../padded-v2-execution-graph-histories/README.md)

#### Partial conditional laws

A reviewer can select `fv-zdr/padded-v2-execution-kernel-lower-graph/v1`
when only some outcome classes have qualified probabilities. Use the same
tapes, arms, levels and nodes as the exact graph. Each row of a deployed
or modeled kernel has a unique `joint_outcome_sha256` and a rational
`probability_lower`. Each column can be empty and its lower bounds must
sum to at most one. At each matched history and allowed action, all lower
bounds in a column must hold simultaneously for the original conditional
law. The initial bounds have the corresponding requirement at enrollment.

Each common outcome keeps the smaller of its two certified masses,
multiplied by its child's agreement bound. For example, an initial
credited mass of 3/5 followed by conditional agreement of 1/2 guarantees
at least 3/10 agreement along that path. Each omitted portion receives
zero agreement credit. The checker uses distinct internal labels to
represent the two remainders during exact arithmetic. A real execution
may produce any outcome in that remainder. The checker takes the least
agreement over permitted actions, including Stop, and reports
`conditional_on_qualified_partial_execution_kernels`.
[Partial execution kernel theorem](../padded-v2-partial-execution-kernels/README.md)

#### Lower bounds from original weighted occurrences

A signed release can substantiate its partial graph with
`execution_law_transfer.kernel_graph_rosters_sha256`. Use this option
when a conditional law is a finite population with known original weights,
even if only some occurrences have a verified outcome. Supply a roster for
each deployed or modeled column that claims positive mass. A column with
only zero lower bounds needs no roster. For example,
if two occurrences of weights 2 and 1 were classified as the same reply
and an occurrence of weight 7 is unclassified, the certified lower bound
for that reply is 3/10. The unknown occurrence stays in the denominator.

The index of format `fv-zdr/padded-v2-execution-kernel-rosters/v1`
contains `kernel_graph_sha256` and a list of `rosters` digests. Each
digest selects a `fv-zdr/padded-v2-execution-kernel-roster/v1` document
with a `context`, an `original_law_sha256` and sparse `labels`. Each
label maps one original `occurrence_sha256` to a `joint_outcome_sha256`.
The independent source of format
`fv-zdr/padded-v2-execution-kernel-original-roster/v1` has the same
context and the complete list of occurrences with their integer weights.
The context binds the graph, tape, arm, column, depth, source outcome
and action. For the initial law, depth is zero and both source outcome
and action are null. The digest-named occurrence and outcome files must
also resolve in the protected evidence directory.

The audit checks every claimed class against its share of the original
weight and reports the classified and unclassified totals per roster.
The mathematical comparison can include every unreported true outcome
class with zero certified weight. The qualifying reviewer establishes
that the population and its weights represent the deployment or model at
that conditional cut, and that each assigned label describes the complete
outcome. The documents stay in the protected release package.
[Roster theorem](../padded-v2-kernel-roster-bounds/README.md)

#### Native evidence for returned graph edges

With history replay selected, a review can also bind
`execution_law_transfer.kernel_graph_native_returns_sha256`. The protected
document has format `fv-zdr/padded-v2-execution-kernel-native-returns/v1`,
the graph and history digests, and a nonempty list of distinct `edges`.
Each entry selects a tape, depth, source outcome, action and destination
outcome, plus a timing `sample` and a `scope_endorsement`. The destination
must be a returned arrival supported by both columns at a reached real-arm
node. The native replay checks the deployed reply against the retained
socket observation, its clock values and the selected read ticket. History
replay checks the reply's public projection.

The original route observer signs the statement produced by `scope`
with purpose `fv-zdr/padded-v2-execution-kernel-native-edge-endorsement/v1`.
It binds both document digests, the five edge coordinates, the complete
sample and the deployed reply digest. The endorsement identifies the
statement, signature and observer key by SHA-256. This binds the
observer's interpretation of one physical return to its graph edge.
It grants no probability credit and adds no public observation.
[Endorsement fields and replay](kernel_graph_native_returns.py)

### Uncertainty in the deployment host-tape weights

An all-policy review can qualify intervals for the probabilities of the
host's random tape. The interval result covers every common tape law
in that set. The adaptive policy can still choose actions after seeing a
reply. Neither the probability of choosing an action nor the distribution
of client timing observations is a host-tape weight.

Set `host_law_intervals` to an object with these fields.

| Field | Meaning |
| --- | --- |
| `by_tape` | One entry for each distinct positive-weight digest in the reference tape law. Each entry has exact rational `lower` and `upper` probabilities. |
| `other` | A `lower` and `upper` bound on the total probability of every other tape, including tapes having zero reference weight. |
| `qualification_sha256` | Digest of the protected evidence for this change of law. It must resolve in the evidence directory and is bound by the signed review. |

The protected evidence must support simultaneous bounds for the same
tape distribution in both experiments. For each named tape that can
receive positive mass, it must also establish that the original
conditional application bound still covers the deployment, including
the workload given that tape, real and ideal replies, timing, and
allowed policies. This premise lets the checker reuse each tape's
audited clipped ceiling. The unreviewed category always costs one.
The digest check establishes which evidence the reviewer selected.
The reviewer qualifies its interpretation and coverage.

`application_bound_with_host_law_intervals` reports the largest weighted
ceiling allowed by the intervals and a feasible common law attaining
that ceiling. It also reports a threshold (`dual_threshold`) whose
independent upper bound (`dual_gap_upper`) must equal the achieved value.
This certificate covers arbitrary real probabilities in the intervals.
If the lower masses sum above one, or the upper masses
sum below one, replay rejects the selection. For example, take two
reviewed tapes with ceilings zero and one. At fixed probabilities 3/4
and 1/4 their weighted bound is 1/4. If the first tape can fall to 1/2,
the second stays at 1/4, and unreviewed tapes can take the remaining
1/4, the worst allowed bound rises to 1/2.

The signed packet plan can report the same calculation under its proposed
packet caps in `packet_sampling_application_projection_with_host_law_intervals`.
The campaign attaches that conditional projection only to an all-pass
outcome. Its separate classified-unit and replayed-row calculations use
their own qualified evidence. Each interval result records the underlying
conditional tape bound's status. The optional
`packet_sampling_host_law_interval_plan` finds the largest common integer
packet-cap floor whose worst allowed law meets the target. Its suggested
map works for every qualified common law in the intervals. At each floor
the checker evaluates the worst law again, since the ordering of tape
charges can change. If even the witnessed bad counts exceed the robust
target, this planner reports the minimum achievable certificate ceiling.
Applying its map requires a fresh signed precommitment before drawing.
[Host-law interval theorem](../padded-v2-host-law-intervals/README.md)

### Choosing caps for the original weighted target

`packet_sampling_original_weighted_target_frontier` gives the largest cap
for each positive tape when every *other* tape keeps its signed budget.
It sums duplicate occurrences at their original weights. On the selected
tape, the available allowance is the total weighted target minus the other
tapes' clipped contributions, divided by the selected tape's weight.
A witnessed violation on another tape must be resolved before this
projection can apply. An alternative cap on the selected tape can repair
its own violation.

These coordinate maxima share one allowance. For example, two equally
weighted tapes with zero fixed charges, unit packet ceilings and signed
caps of zero can each take a cap of 3/5 when the other stays at zero and
the target is 3/10. Taking both maxima would produce a bound of 3/5.

`packet_sampling_original_weighted_plan` computes one map that can be
adopted as a whole. All tapes use the original shared packet roster size.
For a proposed integer floor `J`, assign each tape the larger of `J` and
its witnessed bad count. This gives the smallest possible weighted ceiling
for that floor. The checker finds the largest feasible floor by binary
search. It raises individual caps to one wherever that preserves the tape's
clipped charge, then checks the weighted projection of the emitted map.
The result includes its signed-map input `charge_budget_by_tape`, per-tape
draw counts, total draws and the ceiling at the next integer floor if it
exists. In the example above with ten units, the joint map permits three
units on each tape.

The optimization maximizes the minimum admissible integer cap. Draw counts
are minimal for each chosen cap under the stated all-pass rule; other
allocations may require fewer total draws. If the original weighted ceiling
already exceeds the target at the witnessed bad counts, no admissible map
can meet it with these qualified charges. This identifies a limit of the
calculation. It gives no lower bound on the deployment's distinguishing
advantage.

Adopting a suggested map requires a new signed manifest and a new campaign
precommitment before sampling. The result applies to the reviewed original
host-tape law. [Weighted target theorem](../padded-v2-weighted-packet-headroom/README.md)

The ordinary release ceiling continues to use the existing packet
evidence. Planning runs no draws. Deployment requires a predeclared
campaign and a sound classifier for every credited pass. In particular,
an exterior reserve obtained by taking a minimum across actions need
not identify the same individual passing ticket under every action.
The plan uses only the packet roster. [Residual sampling theorem and calculator](../padded-v2-residual-sampling/README.md)

### Preparing a conditional pairing

Before signing a compact branch, the protected preparer can build its
joint action table from the two original weighted occurrence lists
and eligible child indices. It checks both occurrence marginals, maximizes
the present equal-reply mass reaching those children, and supplies a cut
that independently bounds any other pairing. The release replay still
checks the original history, public projection, timing and actual child
reserves. [Construction and command](../padded-v2-transport-cut/README.md#prepare-a-release-action)

For a complete optional-ticket branch the protected preparer can also
account for different child reserves. It computes the best available
action credit from the original marginal for each eligible reply, takes
the minimum across authorized actions, and replays the prepared graph
from its roots. This yields proposed branch reserves under the supplied
eligibility and timing assumptions. [Whole-branch command and inputs](../padded-v2-reply-reserves/README.md#prepare-a-protected-branch)

The timing-aware preparer derives exclusions from the two original occurrence
columns for each registered action. It binds the proposed timing statement
to the final branch digest for independent review and signing.
[Timing-aware preparation](../padded-v2-reply-reserves/TIMING.md)

### Post-plan campaign replay

The signed `packet_sampling_plan` may precommit a `campaign` object.
It pins `campaign_id_sha256`, `rank_source_key_sha256`,
`classifier_key_sha256` and `sampling_law_sha256` in the protected
evidence directory. Optional `rank_encoding` is `indices` (default)
or `uniform_words`. Replay the independently selected manifest first
to obtain `packet_sampling_plan_sha256`. This identifies the complete
derived per-tape plans, their occurrence ranges, the original manifest
and the proof receipts.

After sampling, supply `--packet-campaign-sha256` on the same release
checker command. It selects a descriptor of format
`fv-zdr/padded-v2-residual-campaign/v1` with `ranks` and `classifications`.
Each selects the statement, signature and public key using
`statement_sha256`, `signature_sha256` and `observer_key_sha256`.
The selected key must match the role in the original signed plan.
Both statements bind `manifest_sha256`, `plan_sha256` and
`campaign_id_sha256`. Each table covers exactly the positive host tapes.

* For `indices`, the rank statement uses format
  `fv-zdr/padded-v2-residual-ranks/v1` and `ranks_by_tape`. Each ordered
  integer is an index into its shrinking pool. A fully certified tape
  supplies an empty list.
* For `uniform_words`, use `fv-zdr/padded-v2-residual-rank-words/v1`
  and `word_streams_by_tape`. Each digest selects the exact original
  bytes, including an empty file when no bytes are required. Out-of-range
  words terminate the attempt. Short or trailing streams fail replay.
  [Word format and selection proof](../padded-v2-residual-draws/README.md)
* The classifier uses `fv-zdr/padded-v2-residual-classifications/v1` and
  also binds `rank_statement_sha256` and `classifier_sha256`. Its
  `results_by_tape` lists every planned unit in draw order. Each entry
  contains `residual_unit`, `occurrence_index`, `row_sha256`, `unit_offset`,
  `outcome` and `evidence_sha256`. Outcomes are `pass`, `flagged` or
  `unresolved`. The evidence file is authenticated by its digest.

Every complete transcript also yields `application_bound_with_classified_units`.
On a tape with original population weight `N`, previously certified good
weight `G`, and `P` distinct residual units classified as passing, the
packet charge is at most `(N − G − P) / N`. Flagged, unresolved and undrawn
units receive no credit. For a population of ten with three previously
certified units and two new passes, the charge is at most one half, even
if another sampled unit is unresolved. This bound requires sound passes
for the original units and the usual deployment correspondence. It holds for
any valid sequence of ranks, including a deliberately biased selection.
The independent uniform sampling premise applies to the all-pass statistical
projection. [Distinct pass proof](../padded-v2-distinct-pass-credit/README.md)

An optional `synchronization_registry_sha256` in the signed campaign pins
a registry of format `fv-zdr/padded-v2-sampled-synchronizations/v1`.
Its `context` binds the profile, proof, host policy and law, action support,
population audit, terminal test and classifier. Its `by_tape` object maps
each original positive tape to a map of original row digests and synchronization
table digests. Every sampled pass must replay its precommitted real and ideal
table for every allowed host action. Once a row passes, all remaining original
occurrences of that row on that tape earn deterministic credit. The receipt
reports this separately under `application_bound_with_replayed_rows`, even if
another sampled unit is unresolved. Applying the result to a deployment
requires the two registered tables to describe its original laws.

Only an all-pass transcript returns the campaign's conditional application
projection. When the predeclared number of draws on every tape makes
`N − G − draws` no greater than that tape's allowed bad weight, sound
passes alone imply every budget on the all-pass event. The joint risk of
false approval is then zero even when the requested risk is positive.
The receipt identifies this decision with `approval_basis` of
`original_unit_count`. Otherwise it records `qualified_sampling_law`.
A flag or an unresolved classification prevents joint approval.
The false-approval risk is a bound on the predeclared decision procedure
under the qualified sampling law. It depends on fresh randomness, fixing
the plan and its authorities before sampling, retaining a single attempt
without selective reruns, and sound classifications for the original
experiment. Signatures establish who endorsed the bytes. Those deployment
premises require independent qualification. The ordinary deterministic
release bound retains its original charges.

The same traversal also counts the original weight of rows whose **full
histories** agree at every reachable stop, including the history retained
by a silent stop. Any Boolean test of those histories on the same tape
then returns equal votes. The `fixed_tables_any_test_packet` report charges
the entire weight of the remaining rows, including distinct histories
that happen to give the same selected vote. It reports the packet bound
per tape, the original weighted mean, and the largest per-tape bound.
This statement fixes the two modeled transition tables and their stopping
semantics. Deployment use across tests requires that their original-law
correspondence and silent-stop votes hold throughout the claimed test
class. The signed application ceiling continues to refer to its selected
terminal test. [Full-history theorem and strict replay](../padded-v2-full-history-packet-bound/README.md)

Replay sums the original weights of disagreeing rows and charges the full
original weight of omitted rows. Repeated rows retain each occurrence's
weight. Zero-weight rows contribute zero. The sum divided by the original
singleton roster mass bounds the packet term. Exterior and uncovered
charges keep their original terms. This route uses the verified same-row
proof and exact modeled ballots in place of quantitative primitive prices.
Applying it requires qualification of both counterfactual executions
under the same original driver, tape, roster, fuel and test. A single
native capture supplies only its reached execution.
[Original same-row ballot proof](../padded-v2-same-row-ballot-bound/README.md) ·
[All-policy paired-ballot composition](../padded-v2-all-policy-same-row-ballots/README.md)

The optional serial witness request has format
`fv-zdr/padded-v2-serial-route-witness/v1`, with `enrollment` and `files`.
The enrollment records the address, launch ID, relay port, relay PID and
start tick, enclave CID, pinned operator and observer keys, and challenge,
using the serial qualifier's parameter names. The files object gives the
SHA-256 of each source by role. Supply `client`, `policy`,
`policy_signature`, `operator_key`, `observer_key`, `installation_signature`,
`observer_signature`, `launch`, `socket_returns` and `serial_capture`. Add
the original `authorized_pending` nomination or the
`authorized_return` and `response_frame` pair if the signed stop used them.
Replay verifies both signatures, the launch identity and CID, and at least
one reached upstream operation with its authorized VSOCK peer sample.
Supply `readiness_before`, `readiness_running`, `readiness_statement` and
`readiness_signature` to verify the pre-forwarding observer endorsement
alongside that route. Replay checks the original launch, selected PCRs
and listener sample against the same installed route. A supplied
`launch_claim` is bound to that readiness statement.
The witness can also include `launch_claim`, `retirement_inventory` and
`retirement_signature` from the local controller. Replay rebuilds the
exact claim from the same signed installation and launch, checks the
original launch is absent from the supplied inventory, and verifies the
enrolled observer's retirement endorsement. The observer establishes
that the supplied inventory was obtained after the original relay's exit.
[Signed route capture](../padded-native-v2-serial-qualification/README.md) ·
[Launch readiness](../padded-native-serial-launch-readiness/README.md) ·
[Local launch controller](../padded-native-serial-launch-custody/README.md) ·
[Protected route witness packaging](../padded-v2-route-witness-packager/README.md)

### Signed release review

`qualification_mode` set to `signed_review` uses the optional-ticket proof,
the original public host policy and population, the scoped cut audit, and
the signed timing assignment. The primitive route also uses the signed
tester costs, while the direct route uses the signed same-row ballots. Its selected signed route
must replay readiness and retirement for the same original lease.
`qualification_sha256` selects a `fv-zdr/padded-v2-release-review-selection/v1`
descriptor with `statement_sha256`, `signature_sha256` and
`observer_key_sha256`. The independent manifest pins the reviewer.

The signed `fv-zdr/padded-v2-release-review/v1` statement has `context`
equal to the full manifest except `qualification_sha256`. Its `lifecycle`
names the verified installation, stop, readiness, original lease and
retirement digests. Its `premises` pins the evidence for exclusive deployment
custody, coverage of allowed host strategies, workload and roster
realization, and deployed observations and timing. The deployment review
establishes trusted inventory provenance, acquisition order and the
exclusive lifetime of the route.

The statement names a `tapes` entry for every distinct positive-weight
original tape. Each entry binds its `price_request_sha256`,
`original_real_law_sha256` and `original_ideal_law_sha256`. The primitive
route additionally names `primitive_reviewer_key_sha256` and the per-tape
`primitive_qualification_sha256`. Each arm law uses
`fv-zdr/padded-v2-reviewed-original-arm-law/v1`. Its `context` comes from
the original orientation, tape, price request, packet attachment and branch
digests. It pins `original_conditional_law_sha256` and
`execution_correspondence_sha256`. These artifacts establish that the
selected tables cover the original returned, absent and stopped outcomes
with their original weights.

#### Conditional full bound for all lawful policies

Set `all_policy_bound` to true to price the signed same-row ballot route
across the allowed policy class on the original positive-weight tape
support. For every priced tape, **both** reviewed original arm laws
must also contain `all_policy_packet_coverage_sha256`. Their law context
includes the exact `all_action_support_sha256`,
`root_assignment_sha256` and `timing_assignment_sha256`, along with
the existing arm, tape, request, attachment and branch digests. The
signed release review pins those law files. The coverage authority
certifies that the covered rows retain the original qualified packet
cuts under every lawful policy in this action registry. The independent
reviewer establishes that this premise holds for the deployed laws.

Replay audits the exterior branches across the signed action registry and
checks their signed roots and timing. Missing or uncertain supporting
evidence earns zero continuation credit under the existing replay. Each
arm's uncovered charge uses its original attached population denominator.
The middle uses the policy-uniform synchronized ballot ceiling for that
tape. A tape without a policy-uniform middle certificate receives the
trivial upper bound of one.

The separate `all_policy_application_bound` adds both exterior losses,
both uncovered charges and that middle bound using exact fractions. It
clips each per-tape total at one before averaging with the original
ordered weights, preserving duplicates. It also reports the maximum
clipped per-tape bound and the original weighted raw sum. These bounds
and their target comparisons require independent semantic qualification.
The existing fields for the selected host and the separate packet-only
report retain their existing meanings.
[All-policy application bound](../padded-v2-all-policy-same-row-ballots/README.md)
· [Per-tape clipping proof](../padded-v2-clipped-tape-allowances/README.md)

The signed all-policy receipt also reports `application_bound_with_audited_exterior`.
For each arm on each positive host tape, it uses the retained mass computed
from the submitted joint tables after root authorization, timing replay
and the minimum across allowed actions. An underclaimed root reserve can
therefore improve the application ceiling using the same signed inputs.
An unauthorized root contributes zero. The per-tape `exterior_by_arm`
records the original total volume, claimed and audited retained weights,
and exact loss reduction. The packet and uncovered terms use the same
original laws. Each tape is clipped before averaging. A lower raw bound
on an already clipped tape can leave its contribution to the average
unchanged. The readout requires the independently qualified original
graph to support the credited reserves throughout the claimed scope.
In the signed two-tape fixture, the raw weighted sum decreases from 7/8
to 3/8 and the average after per-tape clipping decreases from 5/8 to 1/4.
Removing authority for the additional original root occurrences removes
their credit. These fractions come from the fixture's declared laws.
[Audited exterior theorem](../padded-v2-audited-exterior/README.md) ·
[Five-term readout](../padded-v2-branch-reserve-optimum/README.md)

A completed protected campaign can combine this exterior credit with
the distinct classified-unit bound under
`application_bound_with_classified_units_and_audited_exterior`.
A campaign with registered synchronized rows can also report
`application_bound_with_replayed_rows_and_audited_exterior`. Each retains
the qualification requirements of its respective packet bound.

The per-tape primitive descriptor has format
`fv-zdr/padded-v2-primitive-qualification-selection/v1` with
`statement_sha256`, `signature_sha256` and `reviewer_key_sha256`. The
statement uses `fv-zdr/padded-v2-original-tape-primitive-qualification/v1`
and binds its exact original pricing context and all nine `roles`. Each
role commits to its `assumption`, `tier` and exact submitted `claim`.
The tiers are `reviewed_concrete_bound`,
`reviewed_computational_assumption` and `trivial_upper_one`. The fixed
public Noise-name extraction has its own assumption. An ordinary secret-key
HMAC PRF result supplies no ceiling for that slot.
[Public-salt extraction premise](../padded-public-salt-extract/README.md) ·
[Clamped X25519 sampling transfer](../x25519-signed-class-variation/README.md)

The `first_ddh` role may additionally supply a signed `reference_transfer`
with `law`, `encoding`, `proof_sha256`, `upper`, `through_time`,
`through_accesses`, `uniform_bound_sha256` and
`endpoint_correspondence_sha256`. The supported law is
`uniform_nonzero_x25519_sign_classes_with_original_independent_reference`.
The encoding is
`subgroup_generator_8_times_rfc_base_and_8_times_each_challenge_output`.
With the subgroup generator obtained by multiplying the RFC base point by
eight, apply multiplication by eight to the related and independent
challenge output before encoding its Montgomery coordinate.

The reviewer qualifies the same complete tester over the whole reference
support, the exact original independent reference law and the encoding
and sampler correspondence in both DDH endpoints. The reference ceiling
must cover the submitted time and access domain. Replay adds twice the
verified pair variation to the uniform-reference ceiling and clips at one.
The weighted endpoint proof preserves the original contexts, reference
tickets and deck multiplicities in both first-DDH counts. The receipt
identifies that proof alongside the variation proof.
The fixed-public-salt extraction still has its own quantitative premise.
[Original weighted endpoints](../padded-first-ddh-weighted-transfer/README.md)

The receipt verifies these bindings and the conditional arithmetic.
The legacy uniform bound is over the supplied tapes for the selected
host policy. The opt-in all-policy result also uses the independently
reviewed strategy coverage and original all-policy packet premises.

The receipt gives the exact integer rescaling for each arm and each priced
tape, and a common allowance precision. It reports the weighted upper bound
using the original tape mass and the uniform upper bound that applies for any
weights on this support. It also compares the weighted result against the
reviewed threshold and reports whether the uniform result fits the same
threshold. The host's choices to wait, read or stop need no separate
action-frequency estimates.
In optional-ticket mode the receipt identifies the strict proofs for the
original attachment charge and source-qualified timing credit. Applying
them requires the qualified graphs, original ticket laws and timing
assignments for both arms.
[Uniform support and conservative cost proof](../padded-v2-optional-ticket-uniform/README.md) ·
[Selected attachment cost](../padded-v2-selected-release-soundness/README.md) ·
[Source-qualified timing credit](../padded-v2-source-bracket-credit/README.md)

```sh
python3.11 -B proof/padded-v2-serial-release-bound/check.py release.json \
  --expected-manifest-sha256 "$INDEPENDENTLY_REVIEWED_SHA256" \
  --evidence-directory "$PROTECTED_EVIDENCE" --output "$PROTECTED_RECEIPT"
python3.11 -B proof/padded-v2-serial-release-bound/test_check.py
```

Keep the output with the trusted reviewer. Replay checks the selected bytes,
source pins and exact conditional arithmetic. The reviewer still establishes
the external evidence's authority, exclusive deployment custody, the actual
real and ideal laws, applicable primitive bounds and complete tester cost.
The tests exercise synthetic weights and signed fixture data.
[Modeled tester invocations](../padded-v2-serial-direct-tester-work/README.md)
· [Terminal-aware tester invocations](../padded-v2-serial-terminal-tester-work/README.md)

### Apply the bound to an installed response simulator

Use `--installed-response-sha256 DIGEST` with a signed optional-ticket
release and its original singleton ballot selection. This computes a
separate conditional comparison of the original real arm and the
installed simulator for the selected host policy, terminal test and
interactive environment. For each positive-weight original host tape the
calculation adds three bounds, clips their sum at one, and averages with
the original tape weights.

| Term | Endpoints on this tape |
| --- | --- |
| Reviewed application | The original real and reviewed ideal arms under the release's selected test |
| Middle comparison | That same reviewed ideal arm and the original alternate packet driver used by the installed comparison |
| Installed response | The alternate packet driver and the common simulator running the installed response rule |

The middle term permits different original laws and denominators. A
zero needs evidence of equal acceptance probability under the *same*
test, workload, environment and conditioned tape. Qualification of the
middle term can use a stronger correspondence between the authorized
observations. Correct local response predictions alone give no such
correspondence. The installed term is replayed at the exact installed
threshold and includes unresolved prefixes and continuations.
[Original stopped votes and composition](../padded-v2-response-continuation/README.md) ·
[Original occurrence format](../padded-v2-response-continuation-pricing/README.md)

The selected descriptor uses format
`fv-zdr/padded-v2-installed-response-selection/v1` and contains
`observer_key_sha256`, `statement_sha256` and `signature_sha256`.
The signer is the reviewer selected for the original release. The signed
statement has format `fv-zdr/padded-v2-installed-response-release/v1`
and the following fields.

| Field | Meaning |
| --- | --- |
| `manifest_sha256` | Exact original release manifest bytes |
| `installation_sha256` | The fixed public simulator, routing, response rule and original seed law. Its selection must be independent of the live private input. |
| `environment_sha256`, `terminal_test_sha256` | The selected interactive environment and the original host policy's terminal test |
| `limit` | Installed unsigned 64-bit threshold. JSON null enables every word. |
| `tapes` | Exact positive-weight tape support. A null entry reserves one for the entire tape. A credited entry contains `original_law_sha256`, `qualification_sha256` and `correspondence_sha256`. |

Every tape, including one assigned the full ceiling, must refer to the
same installed program and selected test, with defined original execution
laws. A claim of simulator efficiency also requires the installed
program and its public routing to meet the experiment's resource limits.

The first two pins in a credited entry select the continuation calculator's
original and qualification documents. Each original population must contain
exactly the selected environment. The third pin selects a document with
format `fv-zdr/padded-v2-response-endpoint-correspondence/v1`. Its
`context` repeats the statement's manifest, installation, environment,
terminal test and limit, the entry's original law and qualification, the
`host_tape_sha256`, and the original signed release's
`reviewed_ideal_law_sha256` for that tape. It supplies an exact probability `middle_gap_upper`, a
`middle_vote_audit_sha256` selecting original stopped votes, or both.
When both are present their bounds must agree on at least one possible
middle difference. The correspondence includes three protected evidence
digests.

| Evidence field | Qualification |
| --- | --- |
| `conditional_population_identity_sha256` | The original occurrences realize the comparison's joint law of setup, seed, channels and fuel conditioned on this host tape. The row qualifications cover the actual reached cuts. |
| `middle_endpoint_evidence_sha256` | The stated upper bound covers both directions of the middle comparison on these original laws and the selected terminal vote. |
| `simulator_observation_correspondence_sha256` | The candidate endpoint realizes the named installation, its authorized input and delivery histories, timing, stops and environment scoring in the claimed deployment. |

Replay authenticates the signature and evidence bytes. The reviewer
qualifies their meaning. The separate `installed_response_application`
report gives all three terms per credited tape and checks the original
target on their weighted sum. Its `qualified_original_weight` is the
original conditional population's full denominator, including unresolved
occurrences. This report covers its named environment.
A release covering a class of environments requires evidence for that
entire class.

#### Derive the middle comparison from original votes

The optional middle vote audit computes the difference in acceptance of
the selected terminal test under two separately qualified original laws.
The reviewed ideal arm and the alternate driver can have different
numbers of occurrences, weights and denominators. For each arm, divide
known true weight by the full original total to get the lower rate.
Adding unresolved weight to the numerator gives the upper rate. No
pairing of occurrences across the arms is required.

The protected audit document uses
`fv-zdr/padded-v2-response-middle-vote-audit/v1`. It includes the same
`context` as the endpoint correspondence, a `reviewed_ideal_roster_sha256`
and a `ballots` object with `reviewed_ideal` and `alternate` arrays.
The ideal roster has format
`fv-zdr/padded-v2-response-middle-reviewed-ideal-roster/v1`. Its
`context` contains `manifest_sha256`, `host_tape_sha256`,
`terminal_test_sha256` and `reviewed_ideal_law_sha256`, and its `rows`
each contain an `occurrence_sha256` and original integer `weight`.
The alternate population is the installation's already selected
continuation roster on that tape. Both arm totals must be positive.

Each supplied ballot names an `occurrence_sha256` in its own original
population and a `scored_proof_sha256`. The latter selects a document
with format `fv-zdr/padded-v2-response-middle-scored-proof/v1`. It
contains the complete correspondence context extended with
`reviewed_ideal_roster_sha256`, the `arm`, `occurrence_sha256`,
Boolean `ballot`, and a protected `evidence_sha256` for the actual
stopped vote. Omitted occurrences retain their original weights as
unresolved. Qualification must cover the roster's completeness and
each credited score under the selected policy, environment and test.

The `middle_vote_audit` report gives the signed rate difference in both
directions. For the final real-minus-installed interval, replay expands
the ideal rate interval by the reviewed release allowance and the
alternate rate interval by the response allowance, clipping each to
valid probabilities. It intersects their difference with the signed
middle interval expanded by the two allowances. Tapes with only a
scalar ceiling contribute the corresponding symmetric interval. An
unqualified tape contributes `[-1,1]`.

The checker averages the signed endpoints under the original common
tape law and takes the larger absolute endpoint for the final upper
bound. Opposite signed differences on different tapes can reduce this
number for the same fixed terminal test. The report includes both
`original_weighted_real_minus_installed` and the conservative
`average_tape_absolute_upper`. [Marginal and signed mixture proof](../padded-v2-middle-vote-intervals/README.md)

### Replay a randomized private environment

A private environment can make adaptive choices and score its terminal
vote using its own original randomness. Fixing its private tape makes
these callbacks deterministic functions of their reached histories.
The public host and the installed simulator remain fixed. The signed
family replay conditions the two original experiments on the same
private tape law and mixes their conditional stopped votes. Each
conditional release has already accounted for its original host tape
distribution. The two levels of randomness can have different
supports, weights and denominators. Neither party receives the private
environment tape as an extra public input.

The selection, tape identifiers, weights and output report are protected
review material. The command creates a new owner-readable and
owner-writable output file.

```sh
python3.11 -B proof/padded-v2-serial-release-bound/environment_mixture.py \
  --evidence-directory "$EVIDENCE" --expected-selection-sha256 "$SELECTION" \
  --output "$NEW_PRIVATE_REPORT"
```

The selected signed descriptor has format
`fv-zdr/padded-v2-private-environment-selection/v1` and the existing
`statement_sha256`, `signature_sha256`, `observer_key_sha256` fields.
The signed body uses `fv-zdr/padded-v2-private-environment-release/v1`
and has the following fields.

| Field | Evidence selected |
| --- | --- |
| `environment_program_sha256`, `host_strategy_sha256` | One private environment with its original terminal voter and one fixed adversary |
| `profile_sha256`, `installation_sha256`, `limit` | The selected serial profile, common simulator and its installed threshold |
| `private_tape_law_sha256`, `original_private_randomness_sha256` | The common original private tape law and evidence that conditioning preserves its probabilities in both experiments |
| `target` | Exact probability target for the mixture |
| `components` | Entries for exactly the positive-weight private tape identities. Each contains `environment_sha256` and a `qualification_sha256` or JSON null. |

The law document uses `fv-zdr/padded-v2-private-environment-tapes/v1`,
`environment_program_sha256` and an ordered `tapes` array of
`private_tape_sha256` and natural integer `weight`. Repeated occurrences
keep their original weights. Every credited component document uses
`fv-zdr/padded-v2-private-environment-component/v1`. Its `context`
contains the statement's environment program, host strategy, profile,
installation, limit, private tape law and original private randomness
pins, plus the particular `private_tape_sha256` and deterministic
`environment_sha256`. It names the actual `manifest_sha256` and
`installed_response_sha256` for the conditional release. It also selects
three protected evidence documents.

| Evidence field | What the signer qualifies |
| --- | --- |
| `adaptive_environment_and_vote_sha256` | Fixing this tape in the private program realizes the named deterministic environment, including adaptive signals, lawful stops, private deliveries and terminal scoring. |
| `conditional_joint_laws_sha256` | The two conditional release laws realize the original experiments given this tape, with their actual setup, worker, timing, host and simulator randomness. Any required independence at initialization is preserved. |
| `fixed_host_and_simulator_sha256` | The same public host strategy, simulator program, route, seed law and authorized observations are used across components. The private tape cannot reselect their code or add an observation. |

The checker replays each distinct conditional manifest and installed
attachment under the original release reviewer. In version 1 the family
host strategy pin must match each replayed manifest's host policy
descriptor. A signed body with format
`fv-zdr/padded-v2-private-environment-release/v2` instead binds
`host_strategy_sha256` to the exact `policy_sha256` in each replayed
policy descriptor. This lets conditional releases describe different
reached histories under one original adaptive host program. The
reference manifest of every representative component passes the same
check. Original host randomness, vote semantics, and the correspondence
between the program and the reported choices still require qualified
evidence on each tape. Each tape still needs
its own correspondence. A component without qualification contributes
`[-1,1]`. The report averages signed endpoints using the full private
law, then takes the largest absolute value. It also reports the largest
component bound, which covers arbitrary mixing on the same qualified
positive support with the same conditional laws. An application claim
over every environment needs coverage beyond a particular reviewed
family. [Private-tape theorem](../padded-v2-private-environment-mixture/README.md) ·
[Mixture calculator](../padded-v2-private-environment-pricing/README.md)

### Reuse a checked representative environment

A private tape may select a separately signed representative
qualification through its existing `qualification_sha256` field.
The descriptor format is
`fv-zdr/padded-v2-private-environment-representative-selection/v1`.
It uses the same three pins as the family selection and must use the
original release reviewer. The real-arm transfer statement uses
`fv-zdr/padded-v2-private-environment-representative/v1`. The direct
source comparison below uses the v2 statement.

The statement's `context` repeats the exact direct component context for
the target private tape and environment. It also supplies
`reference_environment_sha256`, `reference_manifest_sha256`,
`reference_installed_response_sha256`, `conditional_host_law_sha256`, and
`terminal_test_sha256`. The checker replays the reference release and
installed attachment against that reference environment, profile,
reviewer, host strategy, original conditional host law, test,
installation, and threshold. The reference and target environment
identities must differ. The same three evidence roles as the direct
route qualify the target's conditioning, original joint laws, and fixed
host and simulator. These roles bind evidence supplied by the reviewer.

The signed statement also supplies the following fields.

| Field | Protected evidence |
| --- | --- |
| `common_joint_trials_sha256` | A document of format `fv-zdr/padded-v2-private-environment-common-trials/v1`, with the statement's exact `context` and `tapes` for precisely the positive original conditional host support. Each value is null or the pair `original_law_sha256` and `joint_trial_identity_sha256`. The law must be the original occurrence roster used by the reference attachment on that host tape. The identity evidence qualifies its use as a joint target/reference trial law with the original setup, simulator coins and native scheduling. |
| `callback_equivalences` | A sparse map from positive host tape to ordered, unique `occurrence_sha256` and `equivalence_sha256` pairs. The latter points to a `fv-zdr/padded-v2-private-environment-reached-callback/v1` document containing `context`, `reached_simulator_callbacks_sha256`, and `reference_target_callback_agreement_sha256`. Its context extends the statement's context with `common_joint_trials_sha256`, `host_tape_sha256`, `original_law_sha256`, `joint_trial_identity_sha256`, and `occurrence_sha256`. The evidence qualifies agreement of complete callback answers on reference-reached inputs through the original stopped simulator vote, including callbacks that carry private state and scoring inputs. |
| `real_arm_transfer_sha256` | A scoped deployed-real comparison. Use `fv-zdr/padded-v2-private-environment-real-transfer/v1` for a reviewer-qualified scalar allowance or `fv-zdr/padded-v2-private-environment-real-transfer/v2` for original real vote evidence. The document's `context` adds `common_joint_trials_sha256` to the representative context. |

Each unqualified trial occurrence keeps its original weight. A null
joint trial law contributes simulator gap one on that host tape. The
checker computes the unresolved fraction on each qualified trial
roster and averages it with the full original host tape weights,
including repeated host-tape occurrences. It validates even
zero-weight callback evidence if supplied. With a v1 real-arm transfer,
the reviewer supplies `real_arm_gap_upper` and
`real_arm_evidence_sha256` for the original host-weighted difference
between target and reference deployed-real votes. The checker expands
the reference interval in both directions by that allowance and the
host-weighted unresolved simulator fraction, then clips to `[-1,1]`.
The resulting signed interval enters the original private-tape mixture.
The protected report retains the reference interval and selection, the
transfer allowances, and their per-host-tape evidence.

The reached-environment theorem supplies simulator vote equality on the
qualified trials. Hash and signature replay verify the selected sources
and scope. The stated independent evidence must establish callback
equivalence, the joint law and deployed real-arm correspondence.
The representative route grants no additional simulator input or
observation. [Reached-environment theorem](../padded-v2-reached-environment/README.md)

#### Derive the representative transfer from original real votes

Select a `fv-zdr/padded-v2-private-environment-real-transfer/v2`
document with the original representative transfer context and a
`tapes` map. Each supplied positive original host tape has
`reference_real` and `target_real` entries. An omitted tape contributes
`[0,1]` to each real acceptance interval. Optionally include both
`real_arm_gap_upper` and `real_arm_evidence_sha256` to restrict the
whole-host real difference in both directions.

Each arm entry contains `law_sha256`, `roster_sha256`,
`realization_sha256`, and a sparse `ballots` array. The per-arm
scope adds the exact `host_tape_sha256`, `arm`, and
`arm_environment_sha256` to the transfer context.

| Evidence | Required attachment |
| --- | --- |
| Original law | The reference law pin must match the replayed original real-law review on this host tape. The target law uses `fv-zdr/padded-v2-private-environment-target-real-law/v1` with the per-arm scope and an `evidence_sha256` covering the target deployed-real law. |
| Original roster | A `fv-zdr/padded-v2-private-environment-real-roster/v1` document whose context adds `law_sha256`. Its ordered `rows` identify original occurrences and their integer weights. Each arm has its own positive total. |
| Roster realization | A `fv-zdr/padded-v2-private-environment-real-realization/v1` document whose context also adds `roster_sha256`. Its `evidence_sha256` qualifies completeness and correspondence to the original stopped experiment. |
| Stopped ballots | Each entry binds an original `occurrence_sha256` to a `scored_proof_sha256`. The existing scored-proof format adds `realization_sha256` to the realization context and binds the Boolean vote to the exact occurrence and arm. Its evidence must qualify the selected original stopped vote. |

Each arm's lower rate uses its known true weight. Its upper rate
includes unresolved weight. Both rates retain that arm's full original
denominator. The two real rosters may have different totals, weights,
and occurrence identities.

On each host tape, the checker infers a reference simulator probability
interval from the reference real votes and checked reference gap. It
clips that interval to `[0,1]` and can tighten it with the reference
alternate ballot interval expanded by the installed response
allowance. The unresolved common simulator mass bounds the change from
reference to target simulator. The checker clips the resulting
probabilities to `[0,1]` and intersects the difference between the
target probability intervals with the signed reference gap plus the
real change minus the simulator change.

The final representative result intersects the original host-weighted
average of those signed endpoints with a separate whole-host
composition. The latter uses the original whole-host reference gap
and the weighted real, reference simulator, and simulator change
information. The protected report stores `deployed_real_vote_audit`
and `directed_vote_composition` alongside the original comparison
scope. Using these bounds requires independently qualified original
laws, roster realizations, stopped scores, and common simulator
correspondence. Vote evidence and occurrence weights enter the
protected replay only. [Real-vote intake](representative_real_votes.py)
· [Directed calculation](representative_bounds.py)
· [Strict transfer theorem](../padded-v2-representative-real-transfer/README.md)

#### Compare the target directly through its original alternate driver

The existing representative selector can choose a signed statement
with format `fv-zdr/padded-v2-private-environment-representative/v2`.
The statement adds `target_source_comparison_sha256` and can include
`real_arm_transfer_sha256` to intersect the direct target comparison
with one of the real-arm transfer intervals above. The target source
document uses `fv-zdr/padded-v2-representative-target-source/v1` and
contains the original representative transfer `context` and a
`tapes` map. An omitted original host tape contributes `[-1,1]`.

Each supplied host tape uses the original common trial law and its
checked reference installed-response qualification. The entry supplies
`source_joint_law_sha256`, `deployed_real_comparison_sha256`, and
`source_callbacks`, a sparse map from original occurrence identity to
its source callback proof. The tape scope adds
`host_tape_sha256`, `original_law_sha256`,
`joint_trial_identity_sha256`, `qualification_sha256`, and
`source_joint_law_sha256` to the transfer context.

| Evidence | Qualification |
| --- | --- |
| `source_joint_law_sha256` | The exact same original occurrences and weights realize the reference and target alternate driver and simulator trials, with their original setup, seed, and stopped fuel. |
| `deployed_real_comparison_sha256` | A `fv-zdr/padded-v2-target-real-to-alternate/v1` document at the tape scope. It supplies exact signed `lower` and `upper` endpoints for target deployed-real minus target alternate, and selects `target_real_law_sha256`, `target_alternate_law_sha256`, and `stopped_comparison_evidence_sha256` for those exact laws and votes. |
| Source callback proof | A `fv-zdr/padded-v2-representative-source-callback/v1` at the tape scope plus `occurrence_sha256`. Its `reached_source_callbacks_sha256` and `source_callback_agreement_sha256` qualify equality of complete answers on the original alternate driver's reference-reached consultations and terminal scoring queries. |

The checker credits an original occurrence only when source callback
agreement and simulator callback agreement both cover it, and its
checked reference comparison is clean. Reference evidence can certify
the whole occurrence as clean or certify a matching response and
clean continuation. These three conditions apply to the same original
occurrence. On that occurrence, the checked theorem transfers equality
of the original reference alternate and simulator ballots to the
target alternate and simulator ballots.

Every other occurrence contributes its original weight once to the
residual. The checker expands the separately qualified target
real-minus-alternate interval in both directions by the residual
divided by the original common trial weight, clips to `[-1,1]`, and
averages the original host tapes. With an accompanying real-arm
transfer, both resulting intervals cover the same target score and can
be intersected before the original private-tape average. Replay rejects
an empty intersection. The protected report records the per-tape
credited weights, residuals, evidence selections, and weighted interval
under `target_source_comparison`.

The deployment evidence must establish the original target
real-to-alternate comparison, alternate and simulator occurrence
correspondence, and complete reached callback agreements through the
original stopped vote. The private answers, terminal state, and proof
records are protected replay evidence. Both optional paths use the
existing public observation surface and limit the installed simulator
to its original authorized inputs. [Source intake](representative_source.py)
· [Checked source and target comparison](../padded-v2-source-environment-transfer/README.md)
