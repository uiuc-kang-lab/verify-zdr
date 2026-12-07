# Two enrolled workers at a strict response cutoff

Choose either worker as the interrupted client. After its service publishes and writes the 61,474-byte padded response, let the client's fixed-width read return with the first `k` bytes of that frame, for any `0 ≤ k < 61,474`. This includes zero bytes, a partial header, the header alone and every incomplete body. The I/O contract makes success of that read equivalent to receiving the entire requested buffer. The strict return therefore takes the response-read stop before the client can write a receipt or release a private record. [Socket completion](../padded-socket-completion/completion.rs) · [I/O contract](../../tee/boundary/src/effects.rs)

The protected queue initially holds genuine records for both enrolled addresses. Refusal at the interrupted address leaves the entire queue unchanged. When the survivor completes its read, authenticates its own published response, and successfully writes and flushes its receipt on the addressed route, the private poll returns exactly one record to the survivor's recipient. It removes only the survivor's entry. Polling that entry again returns no record. The receipt contains a four-byte length of 32 followed by the digest of the survivor's ciphertext body, excluding the response frame's four-byte header. Service confirmation uses the retained response in a later scheduled operation. [Addressed poll](../v3-receipt-completion/receipt.rs) · [Original receipt operations](../padded-delivery-receipt/receipt.rs)

The proof uses two independent exchanges, as in the replay. The shared queue premise binds each of its two entries to the corresponding local exchange. The staged socket theorem takes its reader directly from the post-publication portion of `completion::drive`. A ghost value records the original authenticated delivery operation returning status zero and length ten with the expected ten stock bytes in the output buffer. That checkpoint occurs after the receipt writer returns and before the genuine private result is released. This makes writer success a distinct premise that the checker can follow through the registry. [Socket theorem](socket.rs) · [Source extraction and checkpoint](stage_socket.py) · [Queue and capture corollaries](workers.rs)

## Examples from the saved TCP capture

| Interrupted worker (context, attempt) | Returned bytes in three separate runs | Private recipient (context, attempt) | Service receipt bytes in each run |
| --- | --- | --- | ---: |
| A (71, 13) | 3, 4, 61,473 | B (72, 14) | 36 |
| B (72, 14) | 3, 4, 61,473 | A (71, 13) | 36 |

The capture uses separate local pools with socket index zero in each pool. Context and attempt distinguish the two private recipients. Its six interrupted clients emitted zero receipt bytes and delivered zero private records. Both reads were pending before the controller selected the interrupted client. The theorem starts when a read returns. A read that remains pending has no such outcome. [Captured bytes and events](../padded-vm2-interruptions/evidence.json)

## Deployment assumptions

Applying the result to a deployment requires binding the measured client, service and enrolled socket identities to these source operations. The bytes supplied by the client reader must be the stated prefix of the service's own frame, and the I/O implementation must satisfy its count, write and flush contracts. The protected queue must contain the records actually published for those recipients. The cryptographic implementation must realize the modeled authenticated channel and SHA-256 digest. The theorem is conditional on the survivor's operations succeeding and on any later service confirmation being scheduled. Estimating the frequency of these events requires separate deployment evidence.

## Reproduce the strict proof

From the repository root, select the [pinned Verus installation](../../scripts/bootstrap.sh) and run the checker. Python 3, Rust 1.100.0 and Verus 0.2026.11.22.1ce6a59 are required. The checker rebuilds the boundary from source before compiling the socket and queue proof. It also audits all six saved TCP traces.

```sh
source scripts/env.sh
python3 -B proof/padded-vm2-interruption-proof/check.py > /tmp/vm2-interruption-proof.json
```

This AArch64 run used Ubuntu 24.04 for the verifier process because the host's glibc was older than the pinned verifier requires. When invoking the verifier through a container wrapper, set `ZDR_VERUS` to that wrapper, `ZDR_VERUS_TOOLS` to the extracted release directory, and `RUSTUP_TOOLCHAIN=1.100.0` for the host's compiler identity check. The checkout and temporary proof directory must have the same paths inside the container. [Checker](check.py)

The recorded run at base `4f32d9dfef417bfba1822392ce42d6572dc74772` verified 682 boundary checks and 147 socket and queue checks with `--no-cheating --compile`, all with zero errors. The first control replaces a failed read with the service's cached full frame and continues to receipt processing. The second polls the interrupted address with the survivor's successful result. Each failed its target postcondition. The receipt lists the 197 input hashes, verifier and compiler hashes, generated export identities, six examples and both rejected mutations. [Strict proof receipt](evidence.json)
