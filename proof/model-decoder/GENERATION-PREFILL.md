# Native prompt validation and first generated token

On both recorded ARM64 service images, a normal call to the production `generate` at `0xb0dd10` validates the entire prompt before inference. For an admitted prompt of 1 through 2,047 token IDs and a positive output budget, it calls the same decoder once per token, in order, while polling for cancellation. On completing prefill it passes the last call's 151,936 logits to the linked selector. Finite logits publish the first greedy token at `output[0]`. Any infinity or NaN produces the native `NonFiniteLogit` error. [Source generator](../../src/generation_verified.rs) · [Native proof](check_generation_prefill.py) · [Evidence](generation-prefill-evidence.json)

## Entry, validation and early returns

The machine proof starts at the first instruction, with `X0` holding the decoder, `X1/X2` the prompt slice, `X3/X4` the output slice, `X5/X6` the logits slice, `X7` the budget, `X8` the result address and the incoming stack argument holding the cancellation capture. The 160-byte frame saves all twelve incoming `X19–X30` values. Before reading any prompt word, the caller invokes the linked decoder reset. It calls zero-fill on the output and logits slices for precisely four times their respective lengths, skipping each empty span. The checker replays all lengths of the actual zero fill on both binaries. [Caller transitions](prefill_machine.py) · [Reset coverage and memory assumptions](KV-LIFETIME.md)

| First applicable condition | Native result |
| --- | --- |
| Empty prompt | Error 5 |
| Prompt length exceeds capacity | Error 6 |
| First token ID greater than or equal to 151,936 | Error 7 |
| Output has fewer words than the requested budget | Error 8 |
| Logits length differs from 151,936 | Error 9 |
| The initial poll reports cancellation | Zero generated, stop code 3 |
| Zero budget | Zero generated, stop code 1 |
| Prompt exactly fills capacity | Zero generated, stop code 2 |
| All remaining cases | Start prefill at token zero |

Errors write the payload byte at result offset zero and `0xff` at offset eight. Successful early stops write a zero 64-bit count at offset zero and the indicated stop byte at offset eight. The proofs check those write footprints and route the result to output clearing at `0xb0de10` or decoder reset at `0xb0de20` with the original pointers, byte counts and saved register bank. A zero budget at full context returns the output-limit result. Cancellation takes precedence over either limit at that point. The joined cleanup proof returns these records to the original caller with zero output, logits, cache and activations, preserving the decoder allocation and model descriptor. [Native branch partitions](prefill_cuts.py) · [Caller return](GENERATION-CLEANUP.md)

## Prompt ordering and first selection

The validation loop reads word `i` at `prompt + 4*i` and checks the whole unsigned 32-bit token domain. The prefill loop polls again before each decoder call, advances the prompt pointer by four bytes, passes the loaded token in `X1`, and keeps the owner and full logits slice unchanged in the call arguments. The remaining count strictly decreases. The exit occurs exactly when all prompt words have been consumed. The machine ignores the step return word. The established valid decoder, legal token, full logits extent and available cache position supply the successful-step preconditions. [Decoder step](DECODER-STEP.md) · [Sequence theorem](decoder_sequence.rs)

The verifier also follows the out-of-line socket check between the last step and first selection. The inline and out-of-line checks use a single `pollfd`, the captured socket FD, requested event `0x2000` and zero timeout. Each cancels on a negative signed 32-bit poll result or on any returned event bit in `0x2038`. The OS determines the status and event bits. Different polls may have different outcomes. Both service profiles now have a native proof from this check through Linux syscall 73 and back to its actual cancellation decision. [Kernel return and caller verdict](cancellation_poll.md)

The source induction proves that the raw cache after each completed prefix retains previous raw words, its canonical observation equals `generation_verified::replay` for those prompt tokens, and the last logits equal that replay's logits. This applies to the completed prefix on cancellation before cleanup. At successful selection the stored native word equals `sequence(weights, prompt, 1)[0]`. At the post-store instruction `0xb0dfb8`, `X19=0`, `X27` holds the chosen token, `X9` holds the budget, and `X22` holds `capacity - prompt_len - 1`. This is the checked entry to the later emission path. Nonfinite logits enter cleanup with error payload 10. [Prefill induction](generation_prefill.rs) · [Selector](FIRST-MAX.md) · [Subsequent emission](GENERATION-EMISSION.md)

## Verification scope

Per image, the checker proves 187 machine obligations, including ten exhaustive, disjoint branch partitions, and six address and rank facts. All 33 individual path conditions are satisfiable. Twenty-three instruction changes produce counterexamples at named semantic obligations. Strict Verus checks the unmodified decoder crate plus the proof modules. Three source changes exercise reordered input, selection on the first physical logits, and publication of a different index. [Native checks](check_generation_prefill.py) · [Source replay](check_prefill_replay.py)

QEMU entered the original generator 48 times across the two images and two CPU profiles. Forty-four cases reached the original return address with the actual result bytes, preserved register bank, sampled reset bytes, and output/logits canaries checked. Four stopped at the real first decoder entry to observe its arguments. The cancellation-after-validation case changes the live test FD at the first prefill poll. These cases run the original reset, zero fill and Linux poll and use a mapped test decoder without reading checkpoint weights. The numerical decoder and all-prefix results come from the separately authenticated proofs. [Fixtures](generation_prefill_vectors.py) · [Linked numerical proof](DECODER-STEP.md)

The proof uses Capstone and the repository's instruction semantics for the caller. It assumes normal execution, the checked BF16 decoder layout and floating-point profile, immutable mapped prompt and model, nonwrapping mapped slices, disjoint owner/cache/work/stack/output/logits/result storage, and the callee memory and ABI contracts. For fills exceeding 96 bytes, the destination is at least address 64 and its exclusive end is below 2⁶⁴. Where the zero-fill routine probes the hardware, it assumes a readable DCZID_EL0 and successful permitted 64-byte DC ZVA operations. OS polling, interrupts or unwinding outside normal returns, and physical platform erasure have separate scopes. [Decoder memory lifetime](KV-LIFETIME.md)

```sh
source scripts/env.sh
python3 -m pip install capstone==5.0.6
python3 proof/model-decoder/check_generation_prefill.py /path/to/nitro-service --controls
python3 proof/model-decoder/check_prefill_replay.py --verus "$ZDR_VERUS" --controls
python3 proof/model-decoder/generation_prefill_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
