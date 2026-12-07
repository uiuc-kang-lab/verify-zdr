# Handshake dispatch and continuation-owned ciphertext

V2 gives the measured responder a public interface through the handshake reply write. The trusted application continuation retains the established server transport in that epoch, and the approved client retains its own transport. This source adapter makes the two dispatch destinations explicit. [V2 setup and allowed operations](../../assurance/security-experiment-v2.md#shared-setup-and-allowed-operations)

| Public request | Reached operation | Measured-prefix calls |
| --- | --- | ---: |
| Issue, first-flight read or second-flight read | Forward the typed handshake operation once. First-flight observations concern bytes produced by the client peer. | 1 |
| Phase 3 read | Read an already published stock request at the held client buffer’s socket and current offset. | 0 |
| Phase 4 read | Read an already published stock response at the held service buffer’s socket and current offset. | 0 |
| Unavailable application lane, stale offset or out-of-phase read | Preserve the lane and return no fragment bytes. | 0 |

The trusted handoff consumes the reached second flight. The registered client makes the fixed padded request on its own channel. A separate service activation authenticates the request on its retained responder channel and seals the stock response. Each publication writes the endpoint’s existing framed ciphertext to its own I/O sink and flushes it. A successful publication creates a lane that records the exact bytes appended to that sink. Public reads cannot select a plaintext, key, alternative transport, socket for sealing, or source buffer. [Original session operations](../padded-simulator-session/session.rs) · [Publication](buffer.rs)

The dispatcher takes the trusted scheduler’s lane array and a public command. The first and second flights have distinct types in the measured-prefix API. For a phase 3 or 4 read, the proof preserves the entire prefix state and its call count, the other lanes, the directional transport binding, and the addressed published bytes. A returned fragment matches the requested slice and advances its lane cursor. An exact fill leaves the original buffer open until its next positive-budget probe; that probe changes only its public cursor state. A service activation remains separately scheduled. The `source_step` theorem equates the returned answer to the original addressed roster read when the reached slot holds the same published frame and cursor. [Split dispatch and provenance](split.rs) · [Original reader](../padded-simulator-port/port.rs)

## Scope

The fragment theorem covers successfully published buffers. A failed write can have emitted a prefix on its physical stream. It creates no readable lane in this adapter. A failed flush can follow a complete write. Matching those observations, pending physical calls, aborts and costs requires a correspondence with the deployment stream. A pending fragment disposition is distinct from a proof that a physical read returned an absence.

The trusted launcher still has to bind each lane and its I/O sink to the corresponding once-admitted epoch of the same measured-prefix provider. The scheduler supplies these components to the adapter; its public command contains only the address and read coordinates. The abstract handshake provider must realize the original V2 prelude and approved peer operations. Applying the result to the complete experiment also requires binding the authorized fixed stock operands, the generator and the private delivery path, both experiment marginals, and the allowed observations and budgets.

## Reproduce

Use the native Verus and Rust setup from the rank-law proof. From the checkout root, run the following command. [Toolchain setup](../padded-rank-joint-law/README.md#reproduce)

```sh
source scripts/env.sh
python3 -B proof/padded-continuation-port/check.py > /tmp/continuation-port.json
```
