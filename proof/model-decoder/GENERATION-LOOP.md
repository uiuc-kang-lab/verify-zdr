# Re-entering token selection at an arbitrary output index

On each selected ARM64 service image, the generation loop can return to its selector only with a strictly smaller number of available emissions. Let `j` be the number of already generated tokens, `n` the prompt length and `B = min(budget, capacity − n)`. At the header, `0 ≤ j < B`, `0 < n < capacity ≤ 2048`, `budget ≤ output.len()` and the logits contain 151,936 words. After a continuing emission the next index is exactly `j+1 < B`. The positive remaining count drops from `B−j` to `B−j−1`. Thus the caller can enter the selector at most `B` times after prefill, assuming the individual calls return normally. [Machine proof](check_generation_loop.py) · [Source generation loop](../../src/generation_verified.rs)

The first iteration uses the native prefill successor. The induction uses the same saved register bank at `SP+64..SP+160`, the stack argument at `SP+160`, the logits pointer and byte length, the remaining context, the original output pointer and full byte length, and the two distinct budget fields. In particular, `[SP+24]` holds `budget−1` and `[SP+32]` holds `budget`. The true current budget reaches X9 even if incoming volatile registers have arbitrary contents. [Prefill proof](GENERATION-PREFILL.md)

| Native route | Checked effect |
| --- | --- |
| Header `0xb0df90` to the selector and back at `0xb0dfa0` | The real call passes the saved logits pointer and all 151,936 words. The finite return is `(winner << 32) \| 0xa00`. The nonfinite return is `0xa01`. |
| Finite result to `0xb0dfb8` | A four-byte store at `out + 4*j` publishes the winner and preserves all other output words. X27 holds the winner, X9 holds `budget`, and the full live frame survives. |
| Nonfinite result to `0xb0de10` | The caller writes byte 10 at `result` and byte 255 at `result+8`. All other result bytes and all output words retain their entry values until the subsequent output clear. The original owner, logits pointer, byte lengths and save bank are available to cleanup. |
| Publication to the next header or cleanup | The seven feasible outcomes form a disjoint exhaustive partition. They comprise either EOS token, the output limit, the context limit, cancellation before or after a decoder step, and continuation. The two poll observations can differ. On continuation the decoder receives the selected token and the same logits buffer, and the complete successor frame and rank reestablish the header invariant. |

This proof uses the pinned selector's first-maximum and failure results, the one-step decoder and output framing, ordinary call returns and the existing cleanup proof. It checks direct caller stores under the established nonwrapping, separated buffer and stack premises. During a decoder call the owner, cache, logits, and private spills may change according to that callee's own contract. The proof leaves the poll results unconstrained and makes no timing or deployment claim. [First maximum](FIRST-MAX.md) · [Native stopping decisions](GENERATION-EMISSION.md) · [Return and physical stack scope](GENERATION-CLEANUP.md)

On each ELF, 54 validity goals have unsatisfiable negations and all 11 cut conditions have witnesses. Six instruction mutations produce counterexamples. Removing the output-word stride, for example, can escape a first-token test whose output index is zero. QEMU independently ran the complete linked selector at indices 1, 17 and 2,046 with finite and nonfinite logits on two CPU profiles for each image. The checks compared all 2,048 output words, every result byte, the 168-byte live frame and the cut-specific registers. [ARM fixture and comparison](generation_loop_vectors.py) · [Evidence](generation-loop-evidence.json)

```sh
python3 -m pip install capstone==5.0.6
python3 proof/model-decoder/check_generation_loop.py /path/to/nitro-service --controls
python3 proof/model-decoder/generation_loop_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
