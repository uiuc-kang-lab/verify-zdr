# Short positive receives on an outstanding read

A lane owns one stream and one original read ticket. The ticket fixes its socket, phase, frame offset and logical budget. A receive calls the boundary’s single-operation stream interface, limiting the actual buffer to the unfilled portion of the ticket and the selected frame. Its raw observation contains the original ticket, frame cut, physical demand and exact bytes returned by that call. A zero return on a positive physical demand records EOF. An interrupted call preserves the prefix. A failure or a fragment that disagrees with the selected frame leaves the checked prefix intact and stops the lane. [Receiver](demand.rs) · [Stream contract](../../tee/boundary/src/stream.rs) · [Frame-prefix checker](../padded-successor-nitro/returned_prefix.rs)

For a matching positive return shorter than its physical demand, the ticket stays pending with its original budget and the checked bytes extend the prefix. An immediate finish operation is idle. After enough bytes arrive, a separately scheduled finish returns exactly the original backend’s logical slice. The logical end bit is set precisely when the selected frame has fewer remaining bytes than the original budget. It therefore stays clear on an exact fill, including at a frame boundary. [Original backend contract](../padded-interleaved-application/frame_backend.rs)

The roster fixes one outstanding lane per socket. Every accepted operation must match all four original ticket fields. The finite-history theorems cover arbitrary interleavings of receives and finishes, idle calls, wrong tickets and stopping at any prefix. Each lane keeps the same frame and ticket, its accepted bytes grow in source order, and each ticket completes at most once.

The caller supplies the binding of the owned stream and its reached cursor to the indicated socket and frame. For a deployed application, establishing this binding across issuance, socket reuse and frame changes remains separate work. The checked application observer now exposes intermediate returns to its next decision and meters the modeled work. Relating that meter to native execution cost remains open. [Byte-aware observer](../padded-raw-history/README.md) This source result assigns no probability to a return size or timing. A permanently interrupted or stalled stream can leave the ticket pending.

With the pinned Verus launcher and toolchain configured, run the checker from the repository root.

```sh
python3 -B proof/padded-original-demand/check.py
```

The checker compiles the combined source graph and tests independent mutations that shrink the original demand, classify a positive short return as EOF, and allow a second completion. [Checker](check.py) · [Verification receipt](evidence.json)
