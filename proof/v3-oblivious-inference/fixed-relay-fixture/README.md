# Signed private completion with fixed-byte host ingress

The two public synthetic inputs ran on separate non-debug Nitro service and recipient pairs. The host used the fixed-byte outer relay and the ordinary Docker caller startup. Both callers exited successfully. Both runs restored the CPU pool, online CPUs and hugepage inventory and reported no remaining enclaves. The archive retains only public fixture ciphertext, public evidence, measurements and host-owned lifecycle records. The signer and client are the [private-completion enrollment](../private-completion-fixture/README.md).

| Observation | Admitted | Refused |
| --- | ---: | ---: |
| Origin offer body bytes | 4,670 | 4,670 |
| Service offer body bytes | 4,669 | 4,669 |
| Outer successful one-byte receives | 21,457 | 21,457 |
| Outer successful one-byte sends | 21,457 | 21,457 |
| Final EOF checks | 2 | 2 |
| Enrolled host lifetimes | 48 | 48 |
| Host-user instructions from proxy birth to teardown birth | 209,540,312 | 226,756,300 |
| Docker CLI subtree in that interval | 50,160,440 | 67,472,468 |
| Host-user instructions over complete enrolled lifetimes | 95,017,894,979 | 95,028,825,480 |

The widths and socket-operation counts come from the successful-frame semantics and the retained signed-action replay. The per-task PMUs measure user-mode retirement in the enrolled launcher tree. The two sweeps at either end yielded exact totals for this interval in both runs. The refused interval had 17,215,988 more host instructions, while its Docker CLI subtree alone had 17,312,028 more. Both runs forwarded all seven frames with the same number of successful Python socket calls. These measurements still depend on host scheduling, kernel results and runtime execution. The two samples do not determine the cause or distribution of the host-count difference. [Checked report](verified.json) · [Fixed-byte transport and scope](../private-completion-host-scope.md)

To reproduce the native capture, follow the private-completion enrollment's capture command, add `--fixed-relay`, use fresh output paths for the two arms, and store each PMU record beside its corresponding host report. The retained guest evidence binds the caller challenge and epoch to the upstream service offer. The challenger joins the measured launcher record by the public challenge. The host remains responsible for reporting its relay profile and PMUs. [Capture command](../private-completion-fixture/README.md)

To verify the checked-in archive in the pinned proof environment, run the following command. The replayer verifies both guest policies and signatures, checks substitutions and cross-action upstream offers, replays the host births and pinned counters, and compares the recomputed report with the retained JSON.

```sh
python3 private_fixed_completion_pair.py fixed-relay-fixture \
  "$INGRESS_OFFER_VERIFIER" "$SERVICE_OFFER_VERIFIER" "$COMPLETION_VERIFIER"
```
