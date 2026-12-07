# Stopping the guarded serial x86 application on Nitro

Four non-debug launches used the rebuilt x86 EIF, stock native client,
the selected relay and the public two-token fixture. A local development
key signed the policy and per-launch installation. The protected gate
sampled both the enrolled TCP relay and its VSOCK peer before each reached
upstream operation. The public summary preserves the four attempts in order.

| Attempt | Reached cut | Committed socket calls |
| --- | --- | ---: |
| Complete response | The final upstream receive supplied the full 61,474-byte frame including the header. The gate froze before forwarding any response bytes. | 17 |
| First pending attempt | The relay TCP binding changed during the VSOCK enrollment check. The gate did not enroll. | 0 |
| Second pending attempt | The same enrollment check failed on a fresh launch. | 0 |
| Third pending attempt | The gate stopped with ordinal 15 outstanding, a four-byte upstream receive at the response header. | 15 |

In both enrolled runs, the client had accepted its prompt. Five frames
through the request had been forwarded. The stopped projections contain
no local completion or service confirmation. The original guard made
nine upstream custody samples in the complete-response run and eight
in the pending run. The two signed Nitro offers verified at their
recorded times and their signed module IDs matched the respective launches.
The original hardware inventory and huge-page count were restored after
each attempt. [Replay results](evidence.json) · [Guarded collector](../padded-native-v2-serial-capture/README.md)

For the pending run, the controller watched its original gate for a
preselected ordinal, leg, method and demand. A separate thread sampled
the collecting thread's Linux x86 syscall number through procfs. It
observed number 7 (`poll`), then sealed the same outstanding admission.
The third attempt waited five seconds after launch before starting the
relay. A polling task sample provides evidence of a readiness wait.
The existing timed-receive endorsement requires a `recvfrom` kernel entry
and its original timestamp. This run supplies an admitted callback and
leaves that timing premise open. [Pending-receive criteria](../padded-native-v2-signed-pending-cut/README.md)

The physical response bytes are available in the protected capture.
An independently supplied model frame, independent observer endorsement,
and the two deployment probability laws remain open. The attempt counts
describe this acquisition, including its deliberate stops and changed
schedule. They provide no frequency estimate.

## Replay

The protected run directories must be accessible to the reviewer. The
checker replays the original installation signatures, gate geometry,
socket and endpoint custody, public frame prefix, lifecycle and offer
checks. It includes the enrollment failures. The input files remain in
owner-only storage. The public receipt contains evidence digests and
aggregate counts.

```sh
source scripts/env.sh
python3 -B proof/padded-native-v2-hardware-stops/check.py \
    "$PROTECTED_CAPTURE_DIRECTORY" "$PINNED_CLIENT" "$REBUILT_VERIFIER" > /tmp/stops.json
cmp /tmp/stops.json proof/padded-native-v2-hardware-stops/evidence.json
```

The offer verifier digest and its build provenance are recorded with the
[rebuilt EIF](../padded-x86-nitro/rebuild-2026-12-03/README.md).
