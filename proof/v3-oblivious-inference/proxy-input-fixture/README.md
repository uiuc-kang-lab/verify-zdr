# Private input after a measured proxy birth

Both public fixture actions used a prepared detached caller, the enrolled private-completion signer and the fixed-byte outer relay. With `--receipt-cuts --fixed-relay`, the launcher provisions both guests and waits for the service proxy to publish its Linux TID before reading the selected 65-byte fixture. The birth tracer holds the newborn proxy and its creating launcher thread at its two opening sweeps. The proxy has retired zero instructions at that cut. It can signal readiness only after it is released. The two subsequent marker threads bracket the host's release of the request frame and its completed read of the response frame. [Measured launcher and markers](../private_ingress_hardware.py) · [Counter replay](../private_proxy_input_pair.py)

| Measured quantity | Admitted | Refused |
| --- | ---: | ---: |
| Proxy TID | 2,630,112 | 2,644,279 |
| Proxy birth ordinal | 40 | 40 |
| Request and response marker birth ordinals | 41, 44 | 41, 44 |
| Cumulative launcher-tree user instructions at opening | 94,835,028,960 | 94,838,583,449 |
| Relative host count at before-request marker | 35,199,540 | 35,193,532 |
| Relative host count at after-response marker | 100,835,347 | 100,834,242 |
| Relative host count at teardown birth | 160,195,004 | 160,192,921 |
| Docker preparation CLI subtree in that interval | 0 | 0 |
| Host-owned service and recipient managers in that interval | 0 | 0 |
| Outer origin offer and inner service offer body widths | 4,671 and 4,671 | 4,670 and 4,670 |

For the admitted action, the host contribution at either the origin's datagram copy or subsequent credential qualification lies in **[35,199,540, 100,835,347]** user instructions since the proxy opening. For the refused action the corresponding bracket is **[35,193,532, 100,834,242]**. The two reads of each relevant PMU agreed at the measured landmark cuts. Work between those landmarks remains unlocated. The exposed widths also differed by one byte, so the fixed-byte outer relay required 21,458 positive receives and 21,458 positive sends for admission and 21,457 of each for refusal. Each run performed two final EOF reads. [Verified reports](verified.json) · [Receipt event ordering](../signed_receipt_order.rs)

These counts cover the enrolled launcher tree's host-user instructions. The caller running under Docker's daemon and the two guest instruction streams need separate evidence. The guest signatures authenticate the two actions, the enrolled guest identities and the upstream offer binding. The host supplies the lifecycle data and TID associations. The host report also shows successful caller exit, empty final enclave inventory and restoration of the initial CPU pool, online CPU mask and small hugepages.

To recapture, use the private-completion launch command with `--receipt-cuts --fixed-relay`, one fresh output directory per arm, and the pinned retirement events and birth sweeps. To replay the retained data, run the following in the pinned proof environment. It validates both signed actions, cross-action rejection, challenge joins, the three marker identities, per-task PMU sweeps, the prepared-caller enrollment, restored host state and the archived report. [Enrollment and capture](../private-completion-fixture/README.md)

```sh
python3 private_proxy_input_pair.py proxy-input-fixture \
  "$INGRESS_OFFER_VERIFIER" "$SERVICE_OFFER_VERIFIER" "$COMPLETION_VERIFIER"
```
