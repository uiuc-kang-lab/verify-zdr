# Generating the request header from the encoder's completed stores

There is an exact length signal inside the selected ARM64 client before it sends any request bytes. The original encoder first writes the eight-byte record prefix at address A. For a nonempty prompt, take the byte address T and architectural width W of the terminal store in its linked memcpy. The encoded body's length is T + W − A. Adding 25 gives the request ciphertext length, whose four-byte big-endian encoding is the published header. For an empty prompt the direct zero branch identifies a ciphertext length of 33. The signal requires the committed accesses of this particular encoder invocation. [Original encoder](../../tee/nitro/src/protocol.rs) · [Projection and decoder](decode.rs)

For example, 222 and 223 prompt bytes give different headers, `000000ff` and `00000100`. With the prefix starting at address 4096, the two terminal stores have the same instruction address, width, cache-line number and page number. Exact byte addresses distinguish them. This comparison concerns these two projected stores. Other authorized observations can carry additional information. [Strict distinction](decode.rs) · [Permitted observations](../../assurance/security-experiment.md#exact-observation-boundary)

## Native correspondence

The two solvers check the original encoder argument and allocation path for every admitted prompt length from 0 to 16,384 and token budget from 1 to 256. Oversize prompts and invalid token budgets take the early refusal path. On a successful, ABI-conforming allocation, the eight prefix bytes start at the address of the returned buffer. For a nonempty prompt the original encoder calls memcpy with the admitted byte count and destination A + 8. The checks cover the seven terminal store sites, including overlapping writes for short lengths. The large-copy loop retains the exclusive end address and returns to the original encoder. Its positive continuation count decreases by 64. The first such count is at most 16,255. The memory operations require valid readable and writable spans and ordinary architectural completion. The proof gives each loaded data register a fresh symbolic value when checking the copy's control and addresses. [Original machine slices](encoder_machine.py)

The decoder accepts the empty case only at the direct branch from `0x38edec` to `0x38ee00`. Returning to that same join address after a nonempty memcpy carries no empty-prompt evidence. For a nonempty prompt the decoder requires the terminal instruction's own successor, its correct width, and an address span consistent with its length class. A pending or unmatched observation gives no completed four-byte prediction. Matching the two events to the same started encoder, and maintaining their order across concurrent sessions, remain responsibilities of the observation provider. [Verified decoder](decode.rs)

## Native traffic and observation boundary

The checker reuses the post-approval Ready fixture, negotiates the original Noise channel, and invokes the selected encoder and request wrapper. On each of two QEMU CPU configurations it tests twenty public prompt lengths. The observation adapter arms all seven possible terminal store sites together, confirms instruction retirement, and reconstructs the architectural address and width from the selected instruction. A separate process receives the projected addresses, instruction edge and width. It predicts all four header bytes while the independent TCP peer has zero request bytes queued. The fixture then lets the client send and compares the request and return receipt with an independent Noise calculation. Its debugger has access to the emulated client state. The decoder is given only the named projection. [Observation adapter](encoder_observer.py) · [Native queue comparison](../native-request-queue/README.md) · [Receipt](evidence.json)

V1 permits access locations and widths for named observations of an actual execution. Applying this result requires the deployed leakage interface to deliver these particular exact client-side events to the simulator by the header deadline. A relay observing its own socket has a different view. Supplying the private prompt length or adding an unobserved client event would change the experiment. The result prices no deployment probability and leaves the authorized responder, the whole stopped schedule and native private delivery open. [Header deadline](../request-header-source-view/README.md) · [Target experiment](../../assurance/security-experiment.md)

## Replay

Use the pinned client, QEMU, clang, LLD, Triton with both solvers, and Verus. The build uses a temporary directory and the tests open loopback sockets.

```sh
source scripts/env.sh
python3 -B proof/native-encoder-access/check.py --client "$NITRO_CLIENT" \
    --clang "$AARCH64_CLANG" --lld "$RUST_LLD" --qemu "$QEMU_AARCH64" --check
```
