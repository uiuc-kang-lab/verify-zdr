# A candidate measured handshake interface

A production simulator needs a way to answer a fresh public challenge with a genuine attestation and complete the handshake under the responder key in that attestation. This candidate gives a protected component one provisioned epoch. The component runs the service's existing public protocol and keeps the new Noise transport inside that boundary. Its network peer supplies the challenge and first Noise message through the ordinary framed stream. The approved deployment and limits are fixed when the trusted platform provisions the epoch. [Why issuance matters](README.md)

## What the source proof establishes

The checker copies the reviewed boundary crate and adds a proof harness. It takes the contiguous production code from the challenge read in `effects::serve` through the result check on the second write. It uses those source bytes in order, with extra proof statements erased by compilation. [Production service prefix](../../tee/boundary/src/effects.rs) · [Candidate and Verus contracts](prelude.rs.in)

- Every attempted offer comes from `server::start` for the challenge actually read and the approved deployment and limits. The provider selects the key and constructs the responder before seeking evidence for its calculated binding.
- Every attempted handshake reply, including a partially delivered one, belongs to a transport with that same offer, session and two-message transcript. The input used for that attempt is exactly the framed challenge followed by the framed first Noise message.
- On any ordinary return the visible bytes form a prefix of at most those two frames. Returning the protected transport requires both complete writes. The retained transport has sent and received zero application records. The network peer supplies only the public framed stream.
- Safe Rust consumes the epoch on the first attempt. Only a specification function exposes the protected transport to the proof. The external compiler controls check that reusing the moved epoch and extracting the private transport are rejected.

The comparison fixture gives the production service and the candidate identical deterministic provider and I/O outcomes. It checks every input truncation and every allowed output cut on two distinct challenges, as well as failed flushes, key generation, responder construction, issuance and a rejected first message. The test provider emits public marker bytes. The actual client’s signed-document verification is covered by the separate public approval test. [Compiled comparison](prelude_vectors.rs) · [Verification record](prelude-evidence.json)

## Deployment obligations

The proposed ideal-world operation is conditional on a platform that grants only the measured epoch capability. The protected side retains both its provider and the return value. The simulator can schedule the public stream. Safe Rust ownership describes use of a provisioned capability inside that component. Establishing isolation, genuine issuance under the production root and the allowed number of provisions requires a deployment argument.

Instantiating the interface still requires a joint account of real and ideal platform calls, entropy, timestamps, certificate bytes, failures, resource charges and externally visible scheduling, including permanently blocked executions. The proof covers ordinary returns from the public source prefix with admitted buffers. The application simulator must still reproduce the encrypted application traffic under the actual provider distribution. Selecting this capability as part of the security experiment remains an operator and theorem-scope decision. [Experiment v1](../../assurance/security-experiment.md)

Run the checker from the reviewed checkout with the matching Rust and Verus toolchains.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_prelude.py --verus "$ZDR_VERUS"
```

## Adaptive scheduling and partial I/O

Fix a finite step budget `n` and an initial protected platform state. The scheduler can stop at any public prefix or choose an action for any epoch using everything observed so far. The measured device and the proposed ideal device each have their own transition law. Each transition returns the next protected state and one complete public observation. An observation can include a byte together with its timing, transfer progress and permitted side events. The scheduler sees only that observation. A device stalled inside a call can be modeled by a pending observation and a state that waits for another action. [Weighted execution and proof](coupling.rs)

For each state and action, supply a finite joint table with total weight `W > 0` whose two columns have exactly those component transition laws. A row matches when both its complete observation and its continuation state agree. The proof counts the mass of the **first** mismatch across the adaptive execution. Dividing by `W^n` bounds the distinguishing advantage of any final public test. If at most `d` tickets mismatch in any table, the advantage is at most `min(1, n·d/W)`. With the same joint device law in both worlds, pairing each transition with itself gives zero. The proof checks a two-outcome example in which bytes and completion times each have identical marginal distributions, yet testing their equality distinguishes the joint observations with probability one. [Qualification record](coupling-evidence.json)

The compiled comparison runs two independently provisioned test epochs through the production service and candidate. It suspends each worker inside an I/O operation until the test scheduler allows it to resume. Across 36 runs it compared 24,408 paired observations, including all 10,216 delivered bytes, and switched epochs 11,828 times. These counts include repeated observations across runs. Its test provider uses deterministic marker bytes. The comparison stops at the second flush before entering the private application. [Pending-call comparison](blocked_vectors.rs)

Applying the bound to Nitro requires the local transition laws for the actual chosen device in both worlds, including protected successor state and the joint distribution of bytes, time, errors, access and resource events. The finite model assumes a common initial state and finite normalized transition tables. Each fixed adversary tape gives a public scheduler. The prefix theorem ends at the measured handshake. A [continuation theorem](CONTINUATION.md) now passes the retained protected state and public history into a randomized suffix and connects the result to one global Noise traffic-game bound. Constructing the deployment and computational marginals for that theorem remains open.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_coupling.py --verus "$ZDR_VERUS"
```

## A synthetic response on the same measured channel

The candidate now has a one-use operation for the simulator's honest traffic. A successful `start` returns a protected handle containing the responder channel from that exact challenge, offer and two-message handshake. The operation also retains the request and response limits from the provisioned epoch. The only additional caller input to `answer` is the public response body length. [Protected responder](dummy_epoch.rs.in) · [Real-versus-dummy Noise game](../noise-packets/LENGTH-DUMMY-GAME.md)

The operation reads one framed request and opens it with the retained channel. Any attempted application output requires an authenticated request that exactly matches the canonical synthetic request for its length, including its zero request ID. The response uses that channel's sending key, counter zero and empty associated data. Its plaintext consists of the response header, the same zero ID, success status and the requested number of spaces. Every visible write is a prefix of this exact length-prefixed ciphertext. A successful return delivers the whole frame. The handle is consumed even on an ordinary failure. Rust checks that both reusing the consumed handle and reading its protected field fail to compile. [Qualification record](dummy-epoch-evidence.json)

The comparison used 24 fresh two-flight handshakes between real Rust Noise peers over local Linux pipes. The service used its production resolver adapter and an in-process provider that returned its calculated binding as marker evidence. Tests covered payloads through 61,440 bytes, six partial-write cuts, a genuine request from another epoch, authenticated requests carrying a different ID or body, an altered tag, truncation and over-limit inputs. The independent peer checked the full attempted response and its delivered prefix in each partial-write case. The test reads that full attempt inside the instrumented writer. An external peer receives only the delivered prefix. [Compiled peer comparison](dummy_epoch_vectors.rs)

This operation is a proposed ideal-world component. Specializing it to the deployed experiment requires real measured issuance, routing only eligible honest sessions to this operation, and supplying the authorized response length and abort/scheduling behavior from the ideal functionality and fixed leakage. Corrupt clients need their own authorized result. The real client retaining its original private request ID, the model producer's resource behavior, and the genuine Nitro provider still require the rest of the joint real/ideal argument.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_dummy_epoch.py --verus "$ZDR_VERUS"
```

The consuming client counterpart runs the real approval, exchange and receipt path with only the authorized public request length as application input. Its request interoperates with this responder over a freshly established Noise channel. [Honest-client wire operation](CLIENT-WIRE.md)
