# Prepared caller hardware fixtures

The development launcher starts the public-fixture caller in the pinned Docker image before provisioning either Nitro guest. The container uses a read-only filesystem, drops all capabilities, enables no-new-privileges and runs the caller under a non-root UID. After the Docker CLI exits and the container acknowledges readiness, the launcher reads the 65-byte synthetic fixture. Once both guests have been measured, the host sends a one-byte activation and a single fixture packet over the prepared Unix socket. The pinned caller performs the original encrypted exchange. On success the container returns one fixed-size packet carrying a status byte, evidence length and padded public evidence. The launcher removes the container after enclave teardown. [Collector](../private_ingress_hardware.py) · [Detached runner](../prepared_completion_caller.py)

The signed evidence identifies the two measured guests, caller challenge, epoch and authenticated service offer for each action. The host reports the Docker image, helper hash and CLI process identities. The task-lifecycle replay checks the preparation CLI and all its descendants ended before the service proxy was born, no new direct process was created before recipient teardown, and every enrolled task had a continuous pinned user-mode PMU. The independently created caller container, Docker daemon and kernel work are outside that launcher tree. The enclave receipts do not authenticate the host PMU trace. [PMU and ancestry checker](../private_completion_counts.py) · [Enrollment](../private-completion-fixture/README.md)

Run the collector with `--prepared-caller --fixed-relay` and one public fixture per fresh two-guest lifecycle. Replay from the repository root in the pinned proof environment:

```sh
python3 -B proof/v3-oblivious-inference/private_prepared_completion_pair.py \
  proof/v3-oblivious-inference/prepared-caller-fixture \
  /path/to/verify-private-ingress /path/to/verify-public-offer /path/to/verify-private-completion
```

## Results

| Enrolled launcher role, from service proxy birth through first recipient teardown | Admitted instructions | Refused instructions |
| --- | ---: | ---: |
| Launcher | 153,007,325 | 153,231,625 |
| Service proxy and relay threads | 6,794,631 | 6,587,130 |
| Docker CLI and its descendants | 0 | 0 |
| Both Nitro managers | 0 | 0 |
| **Total measured host** | **159,801,956** | **159,818,755** |

The paired host windows differed by 16,799 instructions. The launcher retired 224,300 more and the proxy retired 207,501 fewer in the refused execution. Origin offer lengths were 4,670 and 4,671 bytes, respectively, so the fixed-byte outer relay performed one additional read and write in the refused arm. Both service offers contained 4,669 bytes. Attributing the remaining differences to individual instructions or to the private record requires additional evidence. [Replayed counts and signed actions](verified.json)

The first admitted attempt completed its signed action and passed caller-side checks. The tracer rejected its kernel exit history and emitted no PMU evidence. The archive uses the fresh admitted retry with a fully replayable capture and a fresh refused run. Both restored the original CPU pool, CPU online set, hugepage allocation and empty enclave inventory. End-to-end obliviousness still requires the two guests' counts and receipt placement at adaptive observation cuts.
