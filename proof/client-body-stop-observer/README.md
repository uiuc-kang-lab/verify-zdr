# Observing failure during a native response-body read

When the selected client reaches instruction `0x38432c`, it has stopped reading the response body and starts setting its I/O error code to 3. Both an EOF and a terminal read error can take this path. The original thirteen-location monitor can represent a completed seal, an outstanding opening and both authentication verdicts. The body-stop instruction makes no change to that monitor. Adding this one public instruction location lets the extended monitor identify when a particular client has actually reached the body failure. [Original decoder](../client-access-monitor/README.md) · [Native I/O contract](../model-decoder/client_transport_handoff.md)

The verified decoder runs the original monitor on every delivered event. It emits marker 13 on the additional address for the scheduled and enrolled first-request invocation in phase 5, after seal return. The native graph certificate checks the possible incoming phases and an enclosing set of nodes reachable from that failure block. On every later represented step of that same invocation, the original cipher and verdict marks and the new body-stop mark remain absent. Other invocations can continue freely. Unwatched instruction addresses preserve the decoder state. This result allows ordinary helper suspension and finite cuts. As in the original certificate, summarized helper steps have their stated call and return behavior. [Verified decoder, certificate and suffix theorem](stop.rs)

The checker reruns six live two-client ARM64 fixtures, watching all fourteen locations. The first client's genuine one-byte read remains pending while the second client completes. Completing the frame with its correct or incorrect final byte produces the original accept or reject trace. Peer write-side EOF produces one new body-stop event for slot 0. Immediately before and immediately after that watched instruction executes, erasing its address gives the same old public word, although the instruction has executed only at the second cut. A classifier restricted to that old word cannot distinguish these two cuts. This concerns the instruction projection. The peer also observes its own EOF, and a qualified public syscall or process observer would have a different input. [Original blocked executions](../blocked-client-continuations/README.md) · [Extended replay](evidence.json)

The monitor identifies entry into this particular body-read error block. The actual private return, disposal, the cause of the read failure and the deployment's joint event distribution require their respective evidence. The monitored addresses and stable thread identities are conditional inputs to the software theorem.

```sh
source scripts/env.sh
python3 -B proof/client-body-stop-observer/replay.py "$CLIENT_ELF" \
    --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" --check
```
