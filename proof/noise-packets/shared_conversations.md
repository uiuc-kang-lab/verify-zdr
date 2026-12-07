# Multiple admitted private conversations on one scheduler

The shared collection owns one scheduler, its one game, and an append-only table of private endpoint states. Admission runs the verified resident handoff against that scheduler and the caller's actual resident source pool. An accepted row consumes the selected source client/server pair and records both addresses, the request ID, handler and limits. A rejected admission leaves both the pool and the collection unchanged. Attempts and responder contexts are individually exclusive. Their reservations survive private delivery.

Each operation takes one selected body out of the table and reconstitutes its existing protected conversation with the current scheduler. It runs the original request, serve, response finish, or observed wire routine and parks the returned body and scheduler. The proof gives object equality for every foreign private row and every foreign scheduler seat, including its buffered bytes. The shared application log grows by appending entries. A parked row's ghost response-origin index therefore continues to point to the same addressed responder-send result and its unchanged retained ciphertext.

Private admission, request, response selection and delivery require possession of the collection. The temporary public wire capability borrows a single fixed row and exposes read/write demand, wire progress, public receipt work and client finish. The authenticated response and its release state stay inside the original private row. A successful client receipt flush releases only its own pending response. Private delivery moves out that response once. After a premature delivery attempt, the pending response remains available for a later successful flush.

The executable schedules first prepare two actual handshake pairs in one scheduler, then admit them in reverse attempt order. Both rows run at once with distinct request IDs and handler outputs. Request, response and receipt fragments alternate between rows. In one schedule both private results are delivered. In the other, one receipt flush fails and only its peer delivers. The checks also cover address overlap, premature and repeated delivery, absent rows and once-only service receipt work.

A private collection holder controls all rows. The public per-row borrows support delegated wire work. The [private port interface](private_ports.md) supplies separate client and service authority from admission, with one fixed row and scheduler instance per port. A deployment still needs to connect its registrar and dispatchers to the intended principals and sockets. The verified execution is sequential with arbitrary changes of addressed row between calls. Its admission inputs include the scheduler and resident handshakes prepared by the prior proof. [Resident admission](resident_admission.md) · [Protected receipt work](protected_receipt_work.md)

## Replay

Run the strict verifier, compiled production Snow fixture and mutation controls from the repository root.

```sh
source scripts/env.sh
python proof/noise-packets/check_shared_conversations.py > /tmp/shared_conversations_evidence.json
diff proof/noise-packets/shared_conversations_evidence.json /tmp/shared_conversations_evidence.json
```
