# Reconstructing the complete directed session frames

A successful v2 client-session archive stores all seven frame payloads. The two directional byte streams uniquely determine the ordered source frame journal under its successful-session contract. Each frame uses the four-byte, unsigned big-endian length of its payload followed by exactly those bytes. The chronological roles are client challenge, service offer, client first flight, service second flight, client request, service response and client receipt. Equal frame lengths in the two directions, including the two 48-byte handshake messages, preserve their distinct positions. [Source journal](../client-session-frames/frames.rs) · [Collector](../../tee/release/observe_client_session.py) · [Replayer](../../tee/release/qualify_client_session.py)

**Formal result.** The checker imports the production `word`, `word_bytes`, `read_word`, `write_word` and `effects::frame`, plus the journal’s actual `Frame`, `direction`, `lens` and proved `first_u32` definitions. Verus establishes that `split_one` recovers a complete first payload and its remaining bytes. Induction gives `unique` for two alternating directional streams with the same number of bounded frames. The seven-frame theorem `journal_unique` recovers the typed journal and its prompt and answer byte lengths. `emit_ordered` verifies the executable projection into both streams using the original header writer. The parent’s ordinary successful connect/request and cryptographic preconditions apply when attributing the journal to a client. [Proof](wire.rs) · [Source selection](stage.py) · [Parent receipt](../client-session-frames/evidence.json)

**Checks on retained ARM64 traffic.** The original and framed services are two connections in each paired fixture. The checker recovers their five complete post-approval frames on the short run under both CPU models and the model-answer run under the max CPU. It re-encodes each directional stream with the verified code, compares each frame to the source relay read and concatenates the original relay write groups for that exact phase and destination. It checks that the receipt is the SHA-256 of the response ciphertext payload.

| Native suffix | First | Second | Request | Response | Receipt |
| --- | ---: | ---: | ---: | ---: | ---: |
| Short, original, max and Cortex-A53 | 48 | 48 | 47 | 26 | 32 |
| Short, framed, max and Cortex-A53 | 48 | 48 | 34 | 26 | 32 |
| Model answer, both service roles, max | 48 | 48 | 47 | 36 | 32 |

These numbers are payload bytes. In the model-answer fixture the five framed messages contribute 139 bytes towards the service and 92 towards the client for each connection. Each stream’s digest and the actual per-phase counts of relay write groups are in the receipt. All six native sessions begin after approval. The original captures therefore establish five framed messages per connection. [Native relay evidence](../noise-packets/native_relay_evidence.json) · [New receipt](evidence.json)

**Checks on the collector and replayer.** Four synthetic runs use the ordinary seven payload lengths and force each in-memory read to return at most 1, 3, 32 or 4,096 bytes. The production collector forwards exactly the expected seven frames and retains all payloads. A stub at the offer verifier’s return allows the mapping inside the production replayer to be exercised. A separate control checks that a rejecting verifier prevents this result. These fixtures provide no genuine signed offer. Two equal-length first-flight fields with different bytes produce distinct v2 streams and the same legacy projection. A v1 replay returns no complete wire word. Authenticating an externally received archive requires an independently obtained digest and a trusted observer. [Archive capture and replay](../../tee/release/qualify_client_session.py)

The observed time on each archived row is a whole-second reading after a relay forwarding operation. The result covers complete application frames on a successful observed connection. It leaves syscall timing, TCP segmentation, cancellation, intermediate failure prefixes, remote service receipt consumption, physical disposal, and the distribution of deployment runs to their respective proofs.

## Reproduce

Run from the repository root with the pinned Verus distribution. The checker builds a small fresh proof and host binary, reads the archived native traffic and runs the in-memory collector independently of a network or Nitro device. Four changes to the formal statements or implementation must fail their indicated obligations.

```sh
source scripts/env.sh
python3 -B proof/directed-session-wire/check.py --check
```

A sparse proof checkout can pass `--sources /path/to/full/checkout` at the source revision recorded by the receipt. The two prerequisite receipts and all staged module hashes are checked during replay.
