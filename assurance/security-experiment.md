# Security experiment v1

This is the normative target specification for stronger assurance, **not a
completed end-to-end theorem**. The checked components and outstanding premises
are recorded in [tcb.json](tcb.json). The [implementation status](README.md)
distinguishes completed component proofs from this target. Changes to the
observation boundary, corruption rules, or approved production profile require
a new experiment version.

## Parameters and admitted executions

An instance fixes an approved artifact tuple `P`: exact client and service
executables, target/ABI, build inputs and features, model/tokenizer/configuration
bytes, bootstrap, policy, root certificates, and trusted platform contract.
Approval means operator-approved policy distribution, not merely agreement with
an attacker-supplied policy. The service profile is `confined-nitro/service`
without default features; the trusted client uses `client`. Neither arbitrary
compatibility handlers nor `oblivious-embeddings` is in this profile.

The protocol is the repository's `Noise_NK_25519_ChaChaPoly_SHA256`, with the
exact offer/binding and record encodings in `tee/boundary/src`. One fresh
responder key and one application request belong to each enclave memory epoch.
An epoch is an analysis identity, not an extra wire field or a claim that random
wire identifiers cannot collide. Cryptographic collisions are bad events to
bound. One honest client attempt has its own challenge, approval capability,
handshake state, request identifier and consuming transport capabilities.

Fix finite nonnegative budgets `(t, e, c, b, h, d, a, s)`: total joint
adversary/environment steps,
epochs, client attempts, bytes delivered to protocol inputs, hash/KDF queries,
DH queries, AEAD attempts and signature-verification attempts. Count failed and
malformed attempts and charge the environment's own oracle queries to the same
budgets. Both the adversary and environment are resource-bounded probabilistic
algorithms; the environment is not an unbounded distinguisher. Stop the
experiment before a budget is exceeded. Each
accepted application body is bounded by the negotiated limit, at most 61,440
bytes; attestation evidence is at most 16,384 bytes. These are concrete-security
parameters for the fixed algorithms, not a claim that the implementation
supports arbitrary security parameters.

All prefixes may stop, including in the middle of a write, cancellation, failed
kill, failed poweroff or a blocked syscall. No fairness or eventual shutdown is
assumed. The platform must keep all secret-bearing memory epochs inaccessible
until its specified disposal operation makes reassignment safe. No live
snapshot, rollback, migration, or restart with secret-bearing state is admitted.
Fresh epochs do not imply a globally rollback-proof policy/update system.

## Parties and adversary

The classical probabilistic adversary controls the host, relay, transport
scheduling and every client designated corrupt before its session. It may
create sessions, interleave them adaptively, choose and replay arbitrary bytes,
truncate writes, disconnect, and choose allowed cancellation/failure events.
It knows public model weights and the complete state, requests and answers of
its own clients. It may run public algorithms and guess secrets; those events
are not ruled out by a symbolic unguessability axiom in this target theorem.

Honest client requests are supplied over private environment interfaces. The
environment may choose requests adaptively from its own prior outputs. Honest
coins are sampled internally from the specified client/device entropy
distribution with the required independence; the environment cannot choose
those coins or read honest secret keys. An honest client, trusted guest OS/bootstrap, NSM, operator
approval authority or platform isolation mechanism cannot be corrupted during
an admitted experiment. Post-compromise confidentiality and forward secrecy
after such corruption are not claimed. An environment deliberately disclosing
an honest answer to the adversary does not create an unauthorized disclosure.

## Ideal service interface

The functionality maintains separate records for each epoch and client attempt:

| Operation | Ideal behavior |
| --- | --- |
| `Start(epoch, P)` | Create an empty protected epoch; publish only the approved deployment identity and permitted start observations. At most one worker/session may enter it. |
| `Connect(client, epoch, policy)` | Establish a private endpoint only for the exact approved artifact/deployment and session binding; otherwise reject or stop. The simulator supplies public cryptographic transcript material without access to honest plaintext. |
| `Submit(client, request_id, body)` | Consume the client's one-request capability; reject out-of-profile records. Store the request privately. Accept no second request in that epoch. |
| `Complete(epoch, status)` | Return to that same client a response record with the correct role, request ID and status. On success, its body is the specified tokenizer/model/generation result for this request and approved public inputs; other statuses have empty bodies. |
| `Stop/Dispose(epoch)` | Stop further service; preserve the private epoch until platform disposal. No requirement to erase every physical copy or eventually dispose is imposed. |

The permitted completion relation is the current producer/response contract,
including bounds and cancellation. A simulator may delay or suppress delivery;
it cannot choose a successful body unrelated to the current request. The
functionality gives an attacker-owned client its own response and gives no
client another client's private state. The established response-history theorem
compares executions with equal current request, immutable model, capacities
and status; it does not prove status or timing independence. Occurrence of a
visible completion/failure is accounted for below without publishing the
encrypted numeric status to the host.

## Exact observation boundary

Network application bytes and permitted side observations are distinct typed
channels. The intended ideal simulator must reproduce **every application byte**
observed by the adversary: challenge, offer/evidence, empty-payload handshake,
ciphertext, receipt and framing, including any prefix on failure. The simulator
does not receive honest application plaintext through this channel.

`L` is a fixed projection of an execution trace, with these event constructors:

| Event | Fields that may be revealed |
| --- | --- |
| `Deployment` | Public approved artifact/model/configuration identifiers, capacities, public attestation claims and signature/certificate metadata. |
| `Transfer` | Endpoint/direction, phase, length, attempted/accepted byte count, event order and start/end times. No buffer contents. |
| `Schedule` | Process/thread identity, runnable/block/stop events, syscall kind/result class, cancellation, connection closure, receipt attempted/not attempted, and the actual write cut. No pointed-to byte contents. |
| `Access` | Instruction/control-flow and memory-access locations, read/write direction, width, page/cache/resource observations and their times. No loaded/stored/register values. |
| `Resource` | Allocation sizes, occupancy/counts, execution/traffic budgets, observed exit/failure and availability. No allocator contents, diagnostics containing private data, or private memory dumps. |
| `AuthorizedOutput` | The exact request/response/state voluntarily disclosed by its owner, including attacker-owned client outputs. |

Each event must come from the named projection of the actual execution; there
is no `Leak(bytes)` escape hatch, arbitrary private-state argument, or oracle
that answers adversary-chosen questions about secrets. Public transcript values
such as a fresh public key or attestation binding still require the
cryptographic simulator/origin proof; labeling their length as public does not
authorize arbitrary bytes. The receipt is a fixed function of already observed
authenticated ciphertext, not of the private plaintext.

Timing, access patterns and resource use can themselves reveal information
about inputs. This theorem intentionally protects only beyond that information.
In particular, allowing instruction/access observations is a broad exclusion,
not a claim that they are harmless. `L` is fixed before choosing the adversary;
it may not be widened to explain an unexpected application write. Architecture-
specific event extraction and the connection to real syscalls remain proof
obligations for the selected target. This schema does not claim a completed
machine-trace semantics or constant-time result.

The host sees whether the client sent a receipt and whether a connection
closed. It does not automatically see the encrypted response's numeric status.
An honest client's private status/result is delivered to its environment; a
corrupt client's status/result is an authorized output. Any additional public
error message must satisfy the application-effect proof, not be added to `L`
after the fact.

## Target statement and remaining construction

For every admitted adversary `A` within the budgets and every admitted
environment `Z`, construct one uniform efficient simulator `S_A`, independent
of honest private inputs except for adversary-facing outputs from `F` and the
fixed `L`. Honest clients' private result interface is unavailable to the
simulator. Require:

```text
abs(Pr[Z(Real(P, A)) = 1] - Pr[Z(Ideal(F, L, S_A)) = 1])
    <= epsilon_P(t, e, c, b, h, d, a, s).
```

All probabilities include honest and adversarial randomness and the specified
device-entropy model. The same scheduling/interface restrictions apply in both
experiments. The final proof must construct the simulator and derive its time
and query overhead, reductions to named DH/KDF/AEAD/signature games, challenge
and key-collision terms, and any explicitly bounded entropy failures. No
numerical security level or `epsilon` is currently proved for the complete
service. Assuming that real Noise already realizes this whole experiment would
not discharge this obligation.

The existing symbolic observer proof, source-level effect/lifecycle/response
proofs, checked attestation parsing/acceptance and stream control, and the
[receipt postprocessing reduction](../proof/crypto-pilot/README.md) are reusable
components. The finite uniform-random-tape receipt pilot constructs its own postprocessor and proves zero
additional distinguishing loss with exact local digest-query accounting. It
does not construct `S_A` for Noise. The
[computational Noise model](../proof/noise/README.md) separately proves bit secrecy
and injective correspondences for one key and for a no-compromise multi-context
model with independent static keys and exact public prologues under named
primitive assumptions. Checked production NK scheduling and byte-expression
lemmas now supply a local implementation bridge. Native primitive/typed-group
correspondence, fixed-algorithm instantiation and composition with attestation,
the model producer and this complete leakage experiment remain open. The
[compiled arithmetic pilot](../proof/compiler-pilot/README.md) checks eleven wrapper
instances per supported target, not `P` or the full native-operation model.
The [service machine track](../proof/machine/README.md) additionally covers
selected arithmetic symbols in a distinct service feature build, and explicitly
rejects whole-program completion while the remaining code is uncovered.

The [recorded upstream replays](evidence/crypto-reuse-2026-11-27.json) establish
the complete selected ChaCha20-Poly1305 wrapper suite and ARM64 X25519 object
theorems under their stated premises. SHA-2 replay remains resource-incomplete.
These results leave production dependency selection unchanged. The checked
candidate buffer bridge is conditional on native AEAD/wipe contracts, and the
ordinary Rust adapter is not a proof of those implementations. Exact deployed
bytes, architecture/calling conditions, primitive security and cleanup still
must be connected to this experiment; the replays do not construct its simulator.

The [formal assurance plan](../docs/formal-assurance-plan.md) retains software
refinement, remaining primitive proofs and production integration, native
evidence-wrapper correspondence, effect closure, compiled-artifact preservation
and genuine Nitro acceptance as distinct remaining obligations. Hardware truthfulness, physical isolation and
the stated OS semantics remain explicit premises even after that work.
