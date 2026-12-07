# Protected capture of the native V2 collector

This observer runs the existing collector against a local relay for a previously authorized native x86 launch. It passes the original enrolled address and the two inherited notice writers to the collector. It verifies the operator-signed policy and the selected client digest. No cloud resources are needed by the observer itself. [Capture](capture.py) · [Collector and launcher](../padded-native-v2-live-events/README.md)

Before connecting the upstream relay, the observer binds the accepted loopback peer to the collector's uniquely traced direct child. It retains a process lifetime descriptor and the sealed executable file identity. It checks both endpoints of the established TCP connection and the client-owned descriptor and inode. Each inbound flight checks the same binding again before forwarding. This supplies the original observer's ownership rows for the offer, second flight and response. [Original native ownership check](../padded-x86-nitro/native_client_session.py)

One original observer socket log supplies the clock to both socket adapters and to `Journal`. The observer consumes the addressed prompt from its public ingress after forwarding the second flight and before it starts reading the request. It samples the receipt marker on the private reader after the qualified local fixture return. These samples give ingress times, with the underlying cuts and any earlier child syscalls bounded separately. Both notice-pipe delays and collector stops enter the recorded execution. The public archive contains the original socket data and the fixed public fixture outcome. The separate journal is created as an owner-only file outside that archive. [Ingress](../padded-native-v2-event-ingress/README.md) · [Protected qualification](../padded-native-v2-live-qualification/README.md)

Run on the trusted x86 host with the relay from the selected active enclave lifecycle. Supply its original launch record and an unused archive and journal path.

```sh
python3.11 -B proof/padded-native-v2-protected-capture/capture.py \
  --client "$CLIENT" --policy "$POLICY" --operator-key "$OPERATOR_KEY" \
  --port "$RELAY_PORT" --address "$ADDRESS" --launch "$HOST_RECORDS/launch.json" \
  --output "$SESSION" --journal "$PROTECTED_JOURNAL"
```

The observer produces the five original client-side archive files. The lifecycle capture supplies `launch.json`, `launch-inputs.json`, `result.json` and `cleanup.log` for the same finished session. Put those four files in the archive. Use that complete directory and the separate journal as the inputs to the existing protected qualification. The sidecar binds the exact socket-log bytes and the challenge from the first retained frame. Full qualification checks the signed offer and original launch. [Full archive and checking command](../padded-native-v2-live-qualification/README.md)

The local replay uses Linux ptrace with a sealed fixture executable, two real loopback connections, the actual collector writer and ingress, and the original forwarding workflow. It checks rejection of a crossed socket, the protected journal's permissions, unchanged public frames, and the existing qualifier's clock and enrollment checks. The fixture serves previously captured bytes. The selected x86 client, live event delivery and independent endorsement for the approved deployment still require a hardware witness.

```sh
python3.11 -B proof/padded-native-v2-protected-capture/check.py
```
