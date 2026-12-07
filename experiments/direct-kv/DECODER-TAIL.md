# Feed-forward layers and the public logit return

On the opt-in direct K/V executable, the successful BF16 decoder suffix implements both 1,024-word residual additions and the normalization, gate, up, SiLU and down operations for a supplied layer. At the final layer exit, it reads the last normalization scale from the model, projects against the tied vocabulary matrix and returns all 151,936 public binary32 logits. The return replaces every NaN with `0x7fc00000`, preserves all other bit patterns including negative zero, returns status `255` and restores the original stack pointer and registers X19–X30. The native evidence is bound to ELF SHA-256 `46d3c77da338790665bc581297d5679685667d941b7397a1d9dc36ee339595ea`. [Checker](check_decoder_tail.py) · [Exact inputs and results](tail-evidence.json)

| Decoder offset | Checked interface |
| --- | --- |
| `+0x1334` | From the output projection return, add the 1,024 projected words to the hidden state in 128 eight-word iterations, rounding each addition to binary32. |
| `+0x144c` | Normalize the updated hidden vector into a separate 1,024-word buffer using the current layer's 2,048-byte scale. |
| `+0x14a4`, `+0x14cc` | Multiply the same normalized vector by the layer's gate and up BF16 matrices, producing separate 3,072-word outputs. |
| `+0x14e0`, `+0x1508` | Apply the linked SiLU gate in place, then use its result as input to the 3,072-by-1,024 down projection. |
| `+0x150c` | Add the projected words to the hidden state. Increment the layer index. Layers 0–26 resume at the layer header and layer 27 exits to terminal normalization. |
| `+0x166c`, `+0x16e0` | Use the final 2,048 bytes of the 1,192,099,840-byte model for RMSNorm, then the original 311,164,928 embedding bytes for all 151,936 rows of logits. |
| `+0x16e4` | Scan exactly 18,992 groups of eight words. Check all 256 NaN/non-NaN assignments through every one of the 61 group instructions, then execute the real epilogue through the return at `+0x1600`. |

At both new RMSNorm return addresses the checker executes the complete linked 1,024-lane routine, checking 23,082 native instructions per invocation. It replays the linked matrix groups, SiLU arithmetic and loop frames. The caller and residual checks discharge 134 properties over feasible paths and the range proof checks 28 relationships for all layers, rows and lanes. Twelve native mutations produce counterexamples at the selected semantic checks. QEMU executes the real public-logit suffix and return on two CPU profiles with exceptional input patterns, checking all 303,872 output words and four buffer canaries. [Native caller](decoder_tail.py) · [Memory and arithmetic](tail_arithmetic.py) · [QEMU fixture](tail_vectors.py)

These results use the model's BF16 format and supported floating-point controls, with mapped, nonwrapping and separated code, model, decoder, logit buffer and stack. The active decoder frame is 912 bytes and SiLU's 80-byte private frame is below it. The checker reconstructs the public logit pointer, layer index, format, gate flag and working buffer addresses at their producers. The suffix requires their stated live values on return from the preceding attention/output projection. The head proof now carries these values and every rotated query/key word through the full head path. The complete candidate proof connects all 28 layers from public entry through the final output. [Successful decoder step](COMPLETE-STEP.md) [Head transforms](ROTARY.md) The whole-checkpoint runs in the previous qualification exercised two numerical examples. The candidate has no recorded deployment approval. [Attention proof](ATTENTION.md) · [Prior full-model fixtures](NATIVE.md)

## Replay

```sh
source scripts/env.sh
python3 experiments/direct-kv/check_decoder_tail.py "$candidate_elf" --controls
python3 experiments/direct-kv/tail_vectors.py "$candidate_elf" --clang clang --lld lld --qemu qemu-aarch64
```
