# Receipt work and private delivery on the same conversation

When the protected responder hashes a receipt source, the joined theorem identifies the **exact responder-send row in that conversation's application-game log**. The row has the private owner's registered service context, a response input and the ciphertext returned for that input. The service hashes that ciphertext, including its tag and excluding the length header. The public wire controller learns its length and whether comparison ran. The private owner retains the client's validated result until the client successfully flushes its receipt. [Joined invariant](protected_receipt_work.rs) · [Protected conversation and ticket](protected_conversation.md) · [Receipt work](service_receipt_observation.md)

The service retains an erased index into the existing game log when an authorized response send returns eligible ciphertext. Its retained bytes must equal that row's ciphertext, and its one-use responder permission must be spent. Client operations, partial reads and writes, retries and unrelated events preserve the index and bytes. A complete short receipt hashes them once and closes. A complete 32-byte receipt hashes them once, compares the received body to that digest, and finishes only on equality. The terminal lane rejects another dispatch. The source checks include the original protected request processing, handler authorization, client open and record validation. [Changes applied to the pinned components](protected_receipt_work.patch)

| Service receipt | Client receipt flush | Result |
| --- | --- | --- |
| Complete 1–31-byte receipt | Pending or failed | Service hashes and closes. The private ticket yields no result. |
| Complete 1–31-byte receipt | Successful | Service hashes and closes. The private ticket yields the client's validated record. |
| Full matching receipt | Successful | Service hashes, compares and finishes. The private ticket yields the client's validated record. |
| Full mismatching receipt | Successful | Service hashes, compares and closes. The private ticket yields the client's validated record. |

The client's successful local flush and the service's later verdict are independent observations. A service dispatch preserves the private pending result and release flag. Every public wire operation preserves the client transport, service endpoint and attempt identifier. The existing ownership checks also run against the joined executable. A borrowed wire controller cannot deliver a result or replace the ticket's conversation, and the private owner can consume the ticket once.

The replay stages both pinned predecessors, checks their generated source hashes, and compiles their shared scheduler and production boundary together. Source verification covers 682 production-boundary items and 213 joined items. Seven additional executable schedules inspect the actual service hash input, repeated dispatches, private delivery before and after flush, and the independence of the service verdict. Three mutations change the origin row, the selected responder context, or the condition releasing a private result. [Runtime vectors](protected_receipt_work_vectors.rs) · [Evidence](protected_receipt_work_evidence.json)

```sh
source scripts/env.sh
python3 proof/noise-packets/check_protected_receipt_work.py > /tmp/protected_receipt_work_evidence.json
diff -u proof/noise-packets/protected_receipt_work_evidence.json /tmp/protected_receipt_work_evidence.json
```

This theorem covers one protected conversation on the shared scheduler. The transport handoff still supplies matching private client and service transports. Identifying the game's ciphertext with a deployed Noise send uses the transport-to-game correspondence. Delivery of service bytes over a particular physical connection, CPU timing and deployment authorization require their respective premises. [Protected handoff](protected_conversation.md) · [Native service receipt](../model-decoder/service_receipt.md)
