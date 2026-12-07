# From an encoded prompt to a public chat response

On the original and framed ARM64 service images, the response to a successful, uncancelled generation is the tokenizer's bounded rendering of the model's greedy prefix. The prefix has exactly the returned token count. The tokenizer skips special tokens and uses the smaller of the requested byte limit and the physical response capacity. The result can also be a tokenizer error, for example if a model output ID has no tokenizer entry. The native caller clears the response on error or cancellation. [Generation result](GENERATION-RESULT.md) · [Native text and error returns](TEXT-DECODE.md)

The Verus lemma equates the final physical decoding state with `decode_model(sequence(weights, prompt, count), true, capacity)` for arbitrary valid encoded prompts under the generator and byte-fold premises. The checker binds the two native certificates to the same ELF, the same generator symbol, the same four component records, and the same generation and text specifications. Strict verification with decoder and tokenizer enabled checked 426 items. Three mutations produced proof failures when the renderer consumed the unused token tail, ignored the policy byte limit or read the first token at every position. [Lemma](greedy_text.rs) · [Checker](check_greedy_text.py) · [Evidence](greedy-text-evidence.json)

## Normally entered chat with the complete model

The native fixture loads the 1,192,099,840-byte BF16 checkpoint, enters the linked decoder constructor with context capacity 64, and calls the original chat entry three times using the same live decoder. A previous standalone ARM64 run and a separate encrypted Linux session supplied the expected answer and budget. The format, encode, decoder, token selection, text decoder and cleanup routines all execute inside each binary on the path taken. [ARM64 standalone result](../../validation/linux-aarch64/clean-launch.json) · [Encrypted session](../../assurance/evidence/encrypted-model-linux-2026-11-28.json) · [Native fixture](chat_checkpoint.S)

| Call with user input `What is 2 + 2?` | Returned text | Token count | Stop reason |
| --- | --- | ---: | --- |
| Eight-token budget | `2 + 2 = 4.` | 8 | Output limit |
| Cancellation reported by Linux poll | Empty | 0 | Cancelled |
| Zero-token budget after cancellation | Empty | 0 | Output limit |

The original ELF ran on QEMU's `max` CPU and the framed ELF ran on `cortex-a53`. The two raw output streams matched byte for byte. Each includes the full 24-byte caller result, the entire 32-byte response and both guards, the reset counters, and an OR over all six work slices, 3,670,016 cache words and 17,408 activation words. All live work storage was zero at each of the six returns. The 8,168-byte retired decoder stack interval on these binaries is tracked separately. [Case checks](chat_checkpoint.py) · [Stack lifetime](KV-LIFETIME.md)

The subsequent application theorem joins this generator and renderer to the selected input tokenizer and the record encoder. It derives the production permission relation for an arbitrary admitted request under the documented ordinary-return, memory, floating-point and polling assumptions. [Admitted request to permitted response](APPLICATION-RESULT.md)

```sh
python3 proof/model-decoder/check_greedy_text.py --verus /path/to/verus --controls
python3 proof/model-decoder/chat_checkpoint.py /path/to/original /path/to/weights.bf16 --cpu max
python3 proof/model-decoder/chat_checkpoint.py /path/to/framed /path/to/weights.bf16 --cpu cortex-a53
```
