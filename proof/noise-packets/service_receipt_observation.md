# Service work when a receipt arrives

After the response flush succeeds, a complete receipt of **any length from 1 through 32** causes one hash of the service's retained response ciphertext. The input includes the authentication tag and excludes the length header. Only a 32-byte receipt reaches the digest comparison. This staged extension corrects the earlier lane's early close on a complete short receipt and matches the operation sequence recorded for both selected ARM64 service executables. [Scheduler extension](service_receipt_observation.patch) · [Native service evidence](../model-decoder/service_receipt.md)

| What the service receives | Work on the next dispatch | Result |
| --- | --- | --- |
| Partial header or partial body | None | The reader waits for the remaining bytes. |
| Failed response write or flush, failed receipt read, zero or oversized declared body | None | The protected lane closes. |
| Complete body of 1–31 bytes | Hash the retained response. | Reject the receipt. |
| Complete body of 32 bytes | Hash the retained response, then compare the received body to the digest. | Finish exactly when they are equal. |
| Another dispatch after rejection or completion | None | The terminal verdict persists. |

The frame cursor distinguishes a fully consumed short receipt from a frame error. A complete short or full receipt remains ready for dispatch while another peer runs. Its service lane consumes that cut exactly once. During dispatch it emits no packet bytes and makes no application-game call. The existing packet-step entry point remains available. Its instrumented counterpart also returns the length of the hash input and a Boolean recording whether comparison ran. Ordinary executable callers receive those two fields through the observation argument. The proof tracks the full private operands separately and establishes that a full comparison uses the digest computed on this dispatch. The operation interface permits independent instrumentation. Its default adapter calls the existing digest and equality implementations. [Private operation contract and public observation](service_receipt_observation.rs) · [Original lane and ciphertext retention](application_lane.md)

The theorem identifies calls, arguments, order and final packet behavior. The native certificate verifies the SHA-256 call site and the full-length comparison on each service image. Its independent hash and platform qualifications still apply. The observation records whether a comparison was invoked. Individual comparison instructions, cycle counts, memory-access timing and scheduler preemption remain separate deployment properties. [Native receipt caller](../model-decoder/service_receipt_evidence.json)

Run from the repository root with its Rust and Verus tools.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_service_receipt_observation.py > /tmp/service_receipt_observation_evidence.json
diff -u proof/noise-packets/service_receipt_observation_evidence.json /tmp/service_receipt_observation_evidence.json
```

The checker stages the pinned application scheduler, applies the recorded change and verifies 174 items. An independently recording Rust backend checks the actual hash and comparison arguments across every short length, matching and mismatching full receipts, failed reads, a failed flush and repeated dispatches. The cases include the minimum and maximum response ciphertext sizes. The original scheduler vectors run through the default adapter. Mutations target the short hash, its input, the comparison event, repeated work and premature short-frame rejection. The checker also verifies that the referenced native work sequences agree for the original and framed ELF identities. [Runtime vectors](service_receipt_observation_vectors.rs) · [Checker](check_service_receipt_observation.py) · [Replay evidence](service_receipt_observation_evidence.json)
