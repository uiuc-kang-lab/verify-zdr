# Identifying real request and response records in a scheduler execution

`qualify_real_records` checks whether four addressed application calls from one scheduler execution carry a named request, the authorized response to it and the receipt for that response. On success it returns an opaque certificate identifying both plaintexts and both ciphertexts with production Noise operations on the source pair for that enrollment. This qualification can reject a backend that implements the generic `TrafficOracle` interface and obeys its output types. [Theorem and checker implementation](real_record_oracle.rs) · [Evidence](real_record_oracle_evidence.json)

The callable interface takes `&Scheduler`, `&mut ResidentPool`, the attempt and context, four port indices, the private ID and body, `&mut Handler`, the response limit and `&mut Primitives` for the independent receipt hash. The machine, enrollment and application log are borrowed directly by the checker.

## Which events qualify

A private test instrument records each `Call`, `In` and `Out` directly around the scheduler’s existing `TrafficOracle::apply`. Verus proves the index, address, input variant, `use_original` bit, payload bytes, output variant and output bytes equal their projections from the game’s typed history. No application log is supplied by the caller. The caller chooses four indices. A verified executable predicate accepts exactly the following ordered rows, allowing arbitrary intervening calls. Here `a` is the client attempt, `c` the responder context, `Q` the full request envelope and `R` the full response envelope. [Private history instrument](real_record_oracle_history.rs) · [Scheduler staging](check_real_record_oracle.py)

| Addressed call | Actual operand | Actual result |
| --- | --- | --- |
| Initiator send, `(context c, session a)` | `Request(Q, false)` | Full request ciphertext `Cq` |
| Responder receive, `(context c, session 0)` | `ReceiveRequest(Cq)` | `Silent` |
| Responder send, `(context c, session 0)` | `Response(R, false)` | Full response ciphertext `Cr` |
| Initiator receive, `(context c, session a)` | `ReceiveResponse(Cr)` | The 32-byte digest of `Cr` |

The Boolean is the protected owner’s normal send configuration. In the real arm Snow uses the supplied record. The responder receive port always has a silent result. The separate source decryption establishes which request it authenticates.

## Where the cryptographic facts come from

The checker first verifies that the attempt was originally enrolled under `c`. It borrows slot `a` in the source pool and compares both endpoint transcripts with the scheduler’s actual published first flight, observed responder input and reply, and successful client finish. It then consumes the selected source pair. On success that slot is spent, every other source row is unchanged, the endpoints share the transcript, their directional keys match across roles and all four initial transport counters are zero. A failed record comparison after replay also spends the selected pair. [Resident admission](resident_admission.md) · [Initial channel facts](real_record_oracle_pair.rs)

The production `send_request` constructs `Q` from the request tag, the caller’s eight-byte ID and exact body. The production service opens `Cq`, validates the request, invokes the supplied handler and seals the response chosen by its gate. The client opens `Cr` and validates its ID, status and record length. In both directions the AEAD uses the corresponding handshake-derived key, counter zero and empty associated data. The checker reads all four final source-channel counters immediately before dropping that pair and requires all four to equal one. It also compares the scheduler digest with the selected primitive provider’s hash over the complete response ciphertext, including its AEAD tag. [Production composition](../../tee/boundary/src/composition.rs) · [Source exchange](source_transport_handoff_exchange.rs) · [Concrete interpretation of `incoming`](../../tee/boundary/src/noise_nk.rs)

The certificate states that the submitted records equal `Q` and `R` byte for byte, their submitted and returned ciphertexts equal `Cq` and `Cr`, each receiver authenticates the corresponding plaintext, and the handler’s recorded invocation authorized `R` for `Q`. A non-success handler status is subject to the production header-only rule. The private record witness exists only in ghost state. The test instrument itself retains record bytes in memory for comparison and belongs exclusively to the qualification build.

## Assumptions and scope

The proof uses the production primitive contracts and the existing honest-handshake laws for agreement of X25519 and correct opening of a locally sealed packet. The hash comparison is specific to the selected response. The proof assumes no universal foreign-ciphertext rejection, collision exclusion or equality of opaque game outputs with production crypto. A different authenticated record can exist. The exact byte comparisons determine attribution to this named exchange. [Primitive laws](source_transport_handoff.rs)

The handler is constrained by its verified `allowed` relation. Matching a particular deployed producer also requires its weights, state, cancellation inputs and authorization proof. The qualification uses one still-resident source pair and a completed scheduler application tape. The resulting theorem concerns the four addressed records and the receipt-bearing oracle result. Private wire delivery, final local flush, native trace laws, distributional equality with CryptoVerif and physical-peer attestation have separate obligations. [Private delivery](protected_receipt_work.md) · [Native relay correspondence](native_relay.md)

## Replay

The compiled tests use the production Noise implementation with the pinned Snow resolver for source endpoints and a separate Snow game behind the scheduler. Two interleaved attempts use reverse-numbered responder contexts and the same request ID. The controls exercise a game that seals altered bytes under a legitimate key, a substituted handler answer, a changed receipt, crossed receive operands, a different source handshake and incorrect caller designations. Each check for the second slot still uses its own available source object. [Runtime controls](real_record_oracle_vectors.rs)

```bash
source scripts/env.sh
python proof/noise-packets/check_real_record_oracle.py > /tmp/zdr-real-record-oracle.json
cmp /tmp/zdr-real-record-oracle.json proof/noise-packets/real_record_oracle_evidence.json
```
