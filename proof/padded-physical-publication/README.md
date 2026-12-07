# Physical publication of a continuation frame

A stopped stock request or response can expose bytes to its peer. This proof retains the original endpoint, registered directional streams and frame while tracking two independent offsets. The sender offset counts bytes accepted by returned native writes. The peer offset counts bytes read on the addressed stream and matched to that frame. Both begin at zero for the application frame, even when earlier handshake bytes already occupy the sender stream. [Checked adapter](physical.rs)

| Physical event | Checked effect |
| --- | --- |
| Positive write return | Append exactly the accepted slice of the selected frame. A full write still awaits flush. |
| Interrupted, zero or failed write | Preserve earlier accepted bytes. Interruption permits retry. Zero and failure stop the writer. |
| Failed flush | Keep the complete emitted frame. The writer stops and cannot hand off a continuation lane. |
| Positive peer read | Preserve actual returned bytes. A match within the returned sender prefix advances the addressed cursor by the actual count, which may be smaller than the caller's budget. |
| Read has no return yet | Preserve the open peer, both streams, both offsets and the measured prefix provider. |
| Zero-byte peer return | Record EOF on the selected open peer. A returned error closes this projection as failed. |
| Wrong socket, wrong phase or stale offset | Refuse before I/O and preserve the entire adapter. |
| Successful flush with open peer | Allow custody of the original lane to pass to the next protocol operation. Reading bytes alone never releases it. |

The stepped writer offers the remaining original frame to the boundary's native raw write. The whole-operation view executes the original write-all loop and exposes the loop's existing accepted offset at each return. Both preserve the measured provider and its call count, including failed writes and flushes. The read bridge checks a corresponding roster slot and cursor, then matches a positive native return to the original addressed answer at the actual returned count. This transfer budget excludes any unfilled portion of the caller's outstanding request. [Source staging](stage.py) · [Native write loop](../../tee/boundary/src/stream.rs)

A peer can receive bytes before the sender observes its write return. For one outstanding offered suffix, the ordered-stream lemma characterizes every compatible acceptance count. With a matching peer prefix, its lower bound is the number of observed bytes beyond the sender's previous history, floored at zero. Its upper bound is the length offered. This comparison assumes the peer observations begin at the same ordered stream origin and that no other producer writes that suffix. The executable reader records an unmatched physical observation and stops its cursor projection when the bytes exceed the returned frontier or disagree with the frame. Joining an outstanding sender's subsequent return to such a peer event remains a deployment-history obligation. The adapter uses the trusted caller's registered streams and scheduling decision about whether a call returned. It does not establish platform scheduling, native costs or private receipt success.

## Reproduce

Use the pinned native Verus and Rust environment from the rank-law proof. The checker rebuilds the boundary and privacy exports, stages the continuation and counted native loop, compiles the crate under strict verification and runs six targeted mutations. [Toolchain setup](../padded-rank-joint-law/README.md#reproduce) · [Checker](check.py) · [Receipt](evidence.json)

```sh
source scripts/env.sh
python3 -B proof/padded-physical-publication/check.py > /tmp/physical-publication.json
```
