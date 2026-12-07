# Record origins on the live private channel pair

Each admitted private conversation now carries four proof-only origins for its request send, accepted service opening, authorized response send and accepted client opening. A successful service open and a faithful request send on identical ciphertext yield the named request. A successful client open and a faithful service send on identical ciphertext yield the handler-selected response. The proof follows the original pair after admission through the existing scheduler, handler and validator. It uses one source pair and one handler invocation per served request. [Live theorem](live_record_origin.rs) · [Checked evidence](live_record_origin_evidence.json)

## Sources of the four records

| Origin | Live source |
| --- | --- |
| Request send | The addressed `In::Request` and `Out::Ciphertext` from the private submit operation. The named record contains the request tag, the private account’s original eight-byte ID and the submitted body. |
| Service opening | The actual accepted request buffer immediately after `prepare_service` executes the production decryption, validation, handler call and response encoder. Its ciphertext is the corresponding addressed `In::ReceiveRequest`. |
| Service send | The addressed `In::Response` and `Out::Ciphertext` following that opening. The journal keeps the authorized record chosen by the encoder and the record actually submitted to the backend. It links the send directly to the captured request opening at the preceding query position. |
| Client opening | The newly populated private pending record after `finish` calls the admitted client’s `open` and the production response validator. Its ciphertext is the addressed `In::ReceiveResponse` that returned a receipt. |

The journal starts empty when the scheduler consumes the selected resident pair. Its two key references come from the concrete client and server send directions. The existing handshake theorem identifies each with the other endpoint's receive key and establishes zero initial counters. The strengthened live invariant proves that each receiver’s incoming operation continues to mean opening under that original directional key, nonce zero and empty associated data. The new bookkeeping stores no executable copies, performs no additional cryptographic calls and exposes no private bytes at the public wire API. [Resident admission](resident_admission.md) · [Source channel implementation](../../tee/boundary/src/noise_nk.rs)

A journal origin retains the actual global game-query position and typed call. Initiator calls use the enrolled client attempt and responder calls use the enrolled service context. The private row keeps its first origin in each direction and retains each populated origin through later operations. Updating one row preserves every other entry. Removing the private result after its successful receipt flush also preserves the row's ghost history, so the theorem applies after delivery. The same contracts are exposed at `SharedConversations`, the private ports and the private event ledger. [Proof staging](check_live_record_origin.py) · [Private ledger](ideal_port_events.md)

## What a disagreement proves

`SharedConversations::live_origin_at` takes a row and direction. Its operands and key come from that row’s live history. For a populated send and opening, the opened record is the successful result of `open_model` on the observed input ciphertext. A faithful bounded send submits the named plaintext and returns its exact `seal_model` ciphertext under the same key, nonce zero and empty associated data. The proof uses the primitive’s honest seal/open correctness law. If the incoming ciphertext equals that faithful output, the two records are equal.

If the records differ, one of two conditions holds. The source comparison fails, or the live receiver accepted a ciphertext distinct from the faithful sender’s output on that same directional key and nonce. The source comparison covers length-domain violations, a substituted send operand and ciphertext that fails to equal the selected primitive’s seal. Length-only release can deliberately submit a different operand. The live record history preserves this distinction. [Primitive laws](source_transport_handoff.rs)

A computational bound for the distinct-ciphertext event requires an authenticity argument for the relevant game, key distribution, other authorized encryption queries and cross-session key reuse or exposure. An opaque backend’s equality with the concrete source seal remains an explicit comparison. The theorem conditions on an observed successful private opening. Receipt digest equality, transport delivery, timing, abort probabilities and hardware attestation have separate proof obligations. [Independent real-record qualification](real_record_oracle.md) · [Native relay correspondence](native_relay.md)

## Replay

The checker stages the pinned private ledger and rechecks the complete boundary and scheduler crates. Five changes test the source hooks, row update, directional key and integrity classification. The erased fixture exercises two interleaved owners with reversed attempt/context numbering, rejected registration at the wrong address, early stopping, failed receipt flush and an authenticated response that differs from the invoked handler’s result. [Erased schedules](ideal_port_events_vectors.rs)

```bash
source scripts/env.sh
python proof/noise-packets/check_live_record_origin.py > /tmp/zdr-live-record-origin.json
cmp /tmp/zdr-live-record-origin.json proof/noise-packets/live_record_origin_evidence.json
```
