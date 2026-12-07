# From request bytes to the native tokenizer

The selected Nitro producer accepts up to 16,384 user bytes. On its normal path it supplies no system message and calls the encoder with the original user bytes enclosed by 69 bytes of fixed Qwen framing. At the maximum input length the template uses 16,453 of its allocated 32,768 bytes. The public chat entry also accepts a system message. That case adds the system bytes and 30 bytes of framing, including when the system message is present and empty. [Source template](../../src/tokenizer_format.rs) · [Producer](../../tee/producer/src/lib.rs) · [Native evidence](chat-input-evidence.json)

| Linked operation | Verified result |
| --- | --- |
| Workspace and Linux session | The zeroed allocation requests 32,768 bytes with alignment one. On success the pointer and length survive workspace return, the decoder constructor and session packing into the producer's template slice. |
| Record handling in `serve` | The native cuts check the payload length, the `ZNR1` magic and the big-endian token budget of 1 through 256. The UTF-8 wrapper receives the user slice beginning at byte 17 of the containing packet. Its success leads to the chat call at `0xb0e2b8` with the system pointer zero, input limit 16,384, prompt limit 2,048 and output limit 61,440. |
| Normal chat entry | Replayed caller cuts check the combined system/user length for overflow and policy before formatting, pass the caller's template pointer and capacity, and give the encoder the same validated slice and the original prompt-token and scratch buffers. |
| Formatter at `0xb3c980` | Every byte of each fixed fragment is checked against the source. For either optional-system case, the two native payload copies preserve all input bytes in order. The vector iterations transfer 16 bytes each and the scalar iterations transfer the final 1 to 16 bytes of each nonempty payload. Inputs are copied literally, including NULs and Qwen control strings. |
| Formatter return | Enough room yields the exact template length, its bytes and a zero tail. Insufficient capacity yields the original error and an entirely zero output. Both routes restore the ordinary caller ABI. In the service's fixed allocation every policy-accepted input fits. |
| UTF-8 boundary | The normal wrapper calls the linked 624-byte Rust validator. A successful core result passes through its exact pointer and length. A failure maps to tokenizer error 3. The joint proof shows that the first validator accepts exactly the valid user slices. With a valid user, the second validator reaches the encoder with exactly the formatted bytes. The source theorem also covers the generic optional-system case. [Joint source theorem](chat_input_pipeline.rs) · [Validator machine proof](INPUT-UTF8.md) |

The bounded formatter proof permits each source string to occupy up to 16,384 bytes and a destination capacity up to 32,768 bytes. The service applies the tighter combined-input limit first. The machine proof uses the exact linked symbols and literal data, Capstone's AArch64 decoding, the included native instruction semantics, and Z3. It assumes valid, separate, nonwrapping Rust borrows and ordinary calls with their documented memory frames. The worker's paths from the producer spill to its reload have 24 direct stores, all outside the saved pointer. The 15 intervening calls must respect their pointer arguments and the private caller stack slot. The allocation path assumes successful allocation, decoder construction and subsequent normal session setup. The proof starts its packet checks after record authentication. The joint checker replays the pinned validator and both native wrapper calls, discharging the core UTF-8 premise on these images. The encoder entry is the endpoint. [Machine and memory cuts](chat_input_handoff.py) · [Formatter cuts](chat_format_cuts.py) · [Caller and zero-fill evidence](TEXT-DECODE.md)

Verus classifies a terminal validator state by its consumed prefix and the code point at the next byte. Applied to both physical returns, this rules out reaching the encoder on invalid request UTF-8 and rules out a second rejection after successful formatting of valid strings. [Composed replay](check_chat_input_pipeline.py) · [Joint evidence](chat-input-pipeline-evidence.json)

The QEMU runner enters normal chat on both images with distinct input, decoder and scratch regions. It checks the entire template allocation and both adjacent canaries immediately at formatter return and again at the real encoder or error return. Per CPU and ELF it covers 11 accepted cases, two public input-limit failures and five template-capacity failures. Cases include exact fit, one byte short, the 16,384-byte boundary, Unicode text, literal control strings, optional empty systems, and scalar/SIMD copy boundaries. [Fixtures](chat_input_vectors.py)

```sh
python3 -m pip install capstone==5.0.6
python3 proof/model-decoder/check_chat_format.py /path/to/nitro-service --controls
python3 proof/model-decoder/check_chat_format_utf8.py --verus /path/to/verus --controls
python3 proof/model-decoder/check_chat_input_pipeline.py /path/to/nitro-service
python3 proof/model-decoder/check_chat_input_pipeline.py --verus /path/to/verus --controls
python3 proof/model-decoder/chat_input_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
