# From client verifier calls to a monitored signing history

The staged public client runs the certificate and COSE checks through one serial port. On a scalar-valid check, the port normalizes the public key once, sends that key, the original signed bytes and the 96-byte signature, then receives the oracle's Boolean. It applies the monitor to the same arguments and that Boolean and returns the Boolean to its caller. The ticket holds the normalized key and borrows the two exact input slices until the caller consumes it. Malformed scalars take the existing rejection branch before submission.

`canonical` selects the checked P-384 key identity for this port. `enrollment_point` and `signing_point` use the same normalization for independently reported operations. The lower `enrollment_report` and `signing_report` take an already identified key. The monitor sees these operations only when a caller explicitly reports them. One can report them between a split send and receive on the same port. The higher client call uses synchronous submit and takes an exclusive mutable reference. Its Verus postcondition relates every completed call to the return of that particular operation.

## Statements and capacity

`Port::coherent` equates the underlying completed history with its history at construction followed by exactly the Verify observations, in order. A send adds one outstanding query, appends no observation, and leaves the audit state alone. Its matching receive appends one observed verification, clears the outstanding request and preserves the count of completed plus pending queries. This also holds for a returned false answer. `start_client` snapshots the current history and observation trace after any earlier operations. The verified client preserves this anchor on every returning branch. Its new observations are exactly the normalized, answered source queries appended to that prefix.

`monitored_signing_positions::{reached,unique,increasing}` select a Verify by its ordinal among prior Verifies, allowing arbitrary Enroll and Sign entries. Distinct ordinals give distinct increasing positions even when all request bytes and answers match. For a joined client invocation, `client_position` also locates source query j at trace position anchor length + j and raw oracle history position base length + j. These suffix equations apply to one synchronous invocation on this port.

`coverage` relates the monitor's finite buffers to the registry law. An operative monitor returns the exact sticky missing-signature flag on the entire observed prefix. The first overflowing report preserves the last covered prefix and causes terminal no-verdict. Subsequent queries still go to the oracle and return the oracle's answers. When summed enrollment and signing demand fits both limits (including repeated operations), every prefix is covered. The chronological observation trace and ordinal mapping are proof state. The executable stores only the parent monitor's bounded table and arena, the current ticket, and whatever state the chosen oracle keeps.

## Source binding and replay

The checker joins both independently staged parents at their common client-proof ancestor. It rejects deletions, incompatible same-file changes and overlapping module registrations. Four ghost-only declarations/imports are guarded for ordinary Rust erasure. Their articles are checked for executable functions. All remain enabled in the full Verus run. The port adds synchronous variants to twelve authenticated source bodies including `client::approve` and `offer_qualification::verify_decoded`. The checker compares their erased tokens to their online predecessors after renaming only the monitored call sites. It also checks the exact executable order and arguments of seven port and report methods.

From the repository root, use the pinned workspace toolchain with its offline Cargo cache.

```sh
source scripts/env.sh
export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0
python3 proof/monitored-signing-callback/check.py --check
```

The checker runs the full staged crate under single-threaded Verus with `--no-cheating`, validates semantic controls and compiles and runs a public historical AWS certificate/COSE fixture. Set `TMPDIR` and `CARGO_TARGET_DIR` to ample temporary storage when needed. The fixture replays the same four certificate and one COSE query under covered, missing and exhausted audit conditions; it compares the five request digests and answers with the parent receipt. It also exercises a false reply, repeated equal requests, intervening signing reports and early rejection. The archive covers signature checks at a historical time. It fails the selected service profile and supplies no successful service approval.

## Assumptions

Oracle send and receive must terminate under their contracts, preserve the pending/history relation and return the actual allowed answer. Exact client/native verdict equivalence inherits the online parent's primitive-alignment premise, including the original hash and reached signer verdict. The concrete identity theorem supplies normalized-key correspondence. Authenticating and exhaustively reporting AWS enrollment and issuance, validating signature security and coupling the resulting joint law with a security game remain external. A stopped monitor supplies no final loss verdict.

Auditing uses the caller's bounded storage and may affect work, allocations, timing and resource failure. Its table contains public verification inputs supplied to this interface and the externally reported signing data. Its status is available to the instrumentation owner. The verified source passes neither this status nor its tables to the client or raw oracle as an argument. A deployment must separately account for storage access, timing, allocation and other side channels, truthful observation and any other components sharing state. The proof checks an instrumented source specialization, and the host replay uses a Rust/OpenSSL test build. Deployment of a machine-code monitor, crash or cancellation semantics, concurrent external event ordering and a global leakage or reduction bound remain open.
