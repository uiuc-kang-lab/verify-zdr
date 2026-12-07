# ARM64 initialization of the Qwen3 BF16 decoder

The selected Nitro services pass the model and cache slices to the linked Qwen3-0.6B constructor. On success the constructor returns the original model address and its 1,192,099,840-byte length, the supplied cache address and length, 28 layers, and the requested capacity. It stores an active, empty cache state. Given the ordinary `memset` contract, it clears the complete cache and 69,632 bytes of decoder activations. The constructor never reads a weight byte. The separate source startup proof connects the owned bytes and their deployment digest to the producer that serves the request. [Constructor](../../src/decoder.rs) · [Producer](../../tee/producer/src/lib.rs) · [Startup proof](../../docs/service-composition.md)

The responder's finished-channel proof follows the native handshake result through the service worker's 288-byte copy, including the two transport keys and cipher vtable. [Proof and reproduction](FINISHED-CHANNEL.md)

## Linked control flow and return layout

The successful workspace branch in `LinuxPlatform::session` starts this call setup at `0xb0d268`. It loads the model pointer and size from the two 64-bit state slots at offsets 8 and 16, and the cache pointer and cell count from the workspace slots at offsets 8 and 16. Its direct call at `0xb0d2e4` sets capacity 2048 and places the return record at `SP + 136256`. The 248-byte constructor starts at `0xb3dc04`. Both selected service ELFs have the same bytes at these sites and the same two-lane read-only literal at `0x200290`. [Linked symbols](layout.json) · [Service call judgment](caller.ml)

| First applicable condition | Native effect |
| --- | --- |
| Weight byte count differs from 1,192,099,840 | Returns an error with tag 0. |
| Capacity is zero or greater than 2048 | Returns an error with tag 2. |
| Cache cell count differs from 57,344 × capacity | Returns an error with tag 1. |
| All checks pass | Calls musl `memset` at `0xb8d3b0` twice. The first clear starts at the cache pointer and spans four bytes per cell. The second starts at return-record offset 104 and spans 69,632 bytes. |

Each error writes an eight-byte all-ones discriminator and one tag byte at offset 8, then returns directly without touching the model or cache. On success the descriptor has the following byte layout. The normal return restores SP, the caller’s saved registers and the original link register. [ARM judgments](decoder.ml)

| Offset | Stored value |
| --- | --- |
| 0, 8, 16, 24 | Four 64-bit words containing variant 2, the model pointer, weight byte count and layer count |
| 32, 40, 48, 56 | Capacity, zero, zero and 2,048 words per cache record |
| 64, 72, 80 | Cache pointer, cell count and zero |
| 88–95 | Active byte 1 followed by seven untouched padding bytes |
| 96 | Capacity as a 64-bit word |
| 104–69,735 | Zero-initialized activation storage |

Eight HOL Light machine judgments cover the production call setup, the three error exits and their write frames, the success guard, both zero-call argument lists, and every return field after the second call. A separate decoder symbolically executes all 62 linked constructor instructions across the four paths. Z3 checks path feasibility and refutes eight counterexample queries for guard equivalence and the resulting writes and ABI. Twelve instruction mutations each produce a satisfiable counterexample for a specific guard or output, including a swapped model pointer, a bad clear length, and a corrupted saved link register. [Native path interpreter](transition.py) · [Contracts and controls](check_decoder.py)

The successful whole-call claim assumes mapped, separated live buffers and stack, the linked read-only literal, and normal ABI-conforming returns from `memset` that zero exactly the requested range and preserve other memory. The linked large-fill proof supplies that contract for both constructor sizes under its memory and DC ZVA assumptions. Call-site slice ownership, image loading and authentication of the model digest are separate from this machine check. [Native large zero fills](LARGE-ZERO.md) The first decoder step now has a linked proof for the BF16 token row and its initial hidden activation. [Embedding](EMBEDDING.md)

## Replay

Run each checker with the original or framed service ELF. The kernel checker uses the pinned HOL Light and s2n-bignum source trees. Set `SERVICE_ELF_SHA256` to the selected service hash from the evidence before running the kernel checker. [Proof and fixture evidence](evidence.json)

```sh
source scripts/env.sh
python3 proof/model-decoder/check_decoder.py /path/to/nitro-service --controls
python3 proof/model-decoder/vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64 --cpu max
python3 proof/model-decoder/vectors.py /path/to/nitro-service --cpu cortex-a53
python3 proof/model-decoder/check_kernel.py /path/to/nitro-service \
  --tools /path/to/pinned-tools --sha256 "$SERVICE_ELF_SHA256"
```

The 40 cases run on two CPU profiles for each ELF, giving 160 ARM64 executions. Guest PC traces show that both clears used regular SIMD stores on QEMU’s `max` CPU and the 64-byte `DC ZVA` loop on `cortex-a53`. The tests check the complete return record, its surrounding bytes, cache canaries and all three error priorities. For the six successful capacities in each profile the fixture first fills every cache byte with a nonzero value, then scans all 947,781,632 bytes across those runs. The largest case clears and checks 469,762,048 bytes. [Fixture](fixture.S) · [Cases and return comparison](vectors.py)

The selected BF16 path carries that activation to the first RMS normalization with its layer-zero weight slice. Under the stated FPCR settings, the native reduction, integer square root and scaling loop return all 1,024 normalized output words. [First normalization call](FIRST-NORM.md) · [Norm body and value proof](RMSNORM.md)

The same native BF16 matrix-vector routine computes all 2,048 query, 1,024 key and 1,024 value rows in layer zero. Its loop proof covers positive row counts and positive column counts divisible by eight. [Native projection proof and checkpoint runs](MATVEC.md)

The native caller normalizes and rotates all 16 query heads and eight key heads at every legal position. The 1,024 value projection words are preserved. [Layer-zero head normalization and rotary embedding](HEADS.md)

At native attention entry, the layer-zero record contains the 1,024 rotated key words followed by the 1,024 value words. The used count and pending layer have advanced, and previous records retain their contents. [Native K/V cache append](KV.md)

The linked attention routine computes every grouped-query score and accumulates all 2,048 outputs using the probability words produced by the native softmax. The softmax loop bounds and memory frame are checked across all positions. [Grouped-query attention](ATTENTION.md)

At position zero the native softmax assigns probability 1.0 to every finite score. A NaN or either infinity produces the canonical quiet NaN. The checker follows the linked exponential and final division for all binary32 input patterns. [First-position attention probability](SOFTMAX-FIRST.md)

The linked decoder projects the returned attention through the checked output weights, adds the residual to the original hidden state, and returns the feed-forward RMS normalization. [Output projection and residual](OUTPUT-PROJECTION.md)

The compiled feed-forward block projects gate and up, evaluates SiLU, performs the down projection, and adds the residual. Layer zero reaches the next layer with the checked 1,024-word hidden vector. [Feed-forward block and layer transition](FFN.md)

All 28 layer prefixes select their own weights and publish the current K/V record. On layer 27 the cache advances to the next position while attention receives the original one. [Per-layer numerical prefix and cache rollover](LAYER-ENTRY.md)

The normal final-layer exit now has a native proof through all 151,936 normalized public logit words and the decoder return. [Final normalization, vocabulary projection and logit return](TERMINAL-LOGITS.md)

The native BF16 layer body now carries all 32 persistent caller fields through all 28 output projections, post-attention normalizations, FFNs and residuals. [All-layer computation and frame](LAYER-OUTPUT.md)

The numerical proof connects the original embedding through all 28 layers to the public `Decoder::step` return. A two-token checkpoint checks the resulting logits and raw cache history across consecutive calls. [Full normal decoder step](DECODER-STEP.md)

The native decoder returns the original error tags for invalid token, wrong logit length and full context, preserving every raw byte of separate cache and output buffers. [Argument rejection paths](STEP-REJECTION.md)

The selected service passes the original user bytes to the tokenizer inside a 69-byte Qwen chat frame. The linked formatter also covers optional system messages, capacity failure and its exact native writes. [From request bytes to the encoder](CHAT-INPUT.md)

The native token decoder implements the source UTF-8 transition for every valid saved prefix and input byte, including immediate replacements, insufficient capacity and zero-padded scratch output. [UTF-8 repair and native writes](UTF8-BYTE.md)

The selected generation binary scans all 151,936 raw logits, rejects any infinity or NaN and returns the first numerical maximum on finite input. [Native token selection and return ABI](FIRST-MAX.md)

The native generator's normal entry now covers prompt and buffer validation, cancellation and limit priority, ordered prefill through the real decoder, and the first selected token written at `output[0]`. The prefix theorem also identifies the last logits and the completed cache before early cancellation. [Scope and replay](GENERATION-PREFILL.md)

The complete native `generate` entry now connects checked decoder histories and successive token stores to the production greedy completion, including early failures, cancellation, cleanup and return. [Native generation result](GENERATION-RESULT.md)

The compiled chat caller returns the bounded text decoded from the actual generated-token prefix. The linked UTF-8 state, vocabulary and loops agree with the production text decoder through the original return. [Generation result to decoded text](TEXT-DECODE.md) The joint theorem identifies that prefix as the model's greedy sequence. Both images returned the expected bytes for a real question with the complete model. [Greedy text proof and native executions](GREEDY-TEXT.md)

The native service passes the encryption callback a response record containing the original request ID, status and selected chat bytes. Rejection and cancellation yield header-only records. [Response encoding and sealing arguments](RESPONSE-RECORD.md) The application theorem connects an admitted request and its model bytes to the permitted record and proves that two successful traces produce identical plaintext. [Application result](APPLICATION-RESULT.md)

The worker copies all 288 bytes of the finished channel and the one-use receiver admits authenticated requests of the expected type and length. Each selected ARM64 service also ran with the real checkpoint and independently checked ciphertext on its native entry path. [Encrypted chat and receiver](ENCRYPTED-CHAT.md)

The linked input validator returns the original string slice exactly for valid UTF-8. On invalid data it returns the longest valid prefix and the precise Rust error length. [Generic UTF-8 validation on both service images](INPUT-UTF8.md)

The linked byte-pair encoder selects the lowest-ranked adjacent pair, preserves the leftmost tie, and returns the bounded production token sequence. [Byte-pair lookup and reduction on both service images](BPE.md)

The native prompt encoder returns the exact production tokens or error for the Qwen-formatted request, clears its caller-owned scratch space, and supplies the counted tokens to the real generation call. [Complete encoder result](ENCODER-RESULT.md) · [Encoder driver](ENCODE-DRIVER.md)

The native normalizer returns the production NFC result on arbitrary valid input and preserves the output suffix. The linked piece selector returns the production byte length on every nonempty valid slice within the service bound. [Normalization](NFC.md) · [Piece selection](PIECE.md)
