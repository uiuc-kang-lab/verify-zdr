# First-record authentication events on the two ARM64 fixture profiles

Seven archived native relay schedules have a corresponding execution of the addressed Rust/Snow scheduler. This check compares what each scheduler channel actually sealed or opened with the ciphertexts submitted to and delivered by the native relay. It checks the returned plaintext or rejection, and interprets the five packet-event sites using the thirteen fields of the application authentication theorem. Both client and service fixtures compare their own directional Split outputs, static key, prologue and handshake flights byte for byte with the independently reconstructed fixture values. The two encrypted handshake payloads are the tags on the empty payloads. All first-record calls use counter zero and empty associated data. [Native observations](../model-decoder/interleaved_peers.md) · [Packet event definitions](../packet-authentication-origin/events.rs)

The native data come from the earlier QEMU runs with public deterministic seeds. The first and second flights and every record ciphertext come from the original socket recordings. The reference decoder derives the selected context’s key and authenticates the frame actually delivered there. On each successful service opening the subsequent response witnesses progress beyond the request. On the client the checker compares the numerical result against the original private return, including the authentication error after a crossed response. Every accepted response also has its emitted framed receipt checked against the digest of that ciphertext. The addressed scheduler independently executes the same deliveries with Snow. A test-only observer checks the actual channel inputs, results and exact Split values. The ordinary and observed fixtures must produce byte-identical standard output across all seven schedules. [Projection](recording.py) · [Fixture instrumentation](stage.py)

| Observation | Count |
| --- | ---: |
| Request seals and successful service opens | 14 each |
| Response seals | 14 |
| Successful and rejected client opens | 10 and 4 |
| Client receipt events | 10 |
| Successful opens traced to an earlier relay read of their sender’s frame | 24 |
| Completed model answers checked against their nominated sessions | 2 |

The model-answer schedule returns two completed records. The checker uses each record's own four marked operations and treats the other session's operations as independent observations. The two complete field histories pass the existing application calculator's attribution check. Authenticated cancellation and rejection records contribute packet events while only status-zero model returns enter that last comparison. A crossed receipt can change the service verdict after the client open. [Application observation](../application-authentication-bound/evaluate.py) · [Native model returns](../model-decoder/interleaved_model_answers_evidence.json)

For each successful open the relay had already read the sender’s entire frame before it began forwarding any of that frame to the addressed receiver. The checker compares all thirteen fields at the two operations and records the two relay positions. This establishes an earlier sender for those 24 opens even across concurrent fixture processes.

The recorded total order belongs to the addressed scheduler replay. Independent native processes can execute concurrently between relay observations. The comparison covers these seven real-message fixture schedules, their selected software and the known test seeds. Deployment probabilities require a population and a comparison with the full shared-bit game. The test-only Snow build compares the deterministic keys internally.

From the repository root, with the pinned offline Rust dependencies and the Python dependencies of the native relay checker installed, run

```sh
source scripts/env.sh
python3 -B proof/native-packet-events/check.py --check
```
