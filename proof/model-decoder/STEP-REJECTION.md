# Early returns from the native decoder

On both recorded ARM64 service images, `Decoder::step` at `0xb3dcfc` checks the token, logits length, then current position. The checker follows each branch through the common epilogue and the actual `RET` at `0xb3f338`. It compares the decoded path predicates with the three Rust guards over arbitrary unsigned 64-bit arguments. When all guards pass, the machine reaches `0xb3dd70`. [Production step](../../src/decoder.rs) · [Linked checker](check_step_reject.py) · [Results](step-reject-evidence.json)

| First failed guard | X0 result | X8, X9 on return | Original owner fields read | Instructions from entry through RET |
| --- | ---: | --- | --- | ---: |
| Token ≥ 151,936 | 3 (Token) | 151,935 and 151,936 | None | 28 |
| Logits length ≠ 151,936 | 4 (Output) | 151,935 and 151,936 | None | 30 |
| Position ≥ capacity | 2 (Context) | Capacity and position | 64-bit position at +40 and capacity at +96 | 38 |

All three cases restore the original SP and return to the original X30. X1–X7 and X10–X30 retain their exact entry values. The last unsigned comparison determines NZCV. The decoded rejection paths consist of integer instructions and leave every SIMD register, FPCR and FPSR unchanged. No call is made. Both stack-probe loads execute before any argument can be rejected.

Let `sp` be the bottom of the 8,576-byte local frame. All three paths write the twelve saved words at `sp + 8480 .. sp + 8575`. Only the context path also writes the eight-byte fields at `sp + 88` and `sp + 128`. For arbitrary input memory, the symbolic store-array check proves that every byte outside these intervals retains its old value. With separate mapped stack, owner, cache and output storage, the complete decoder, every raw K/V byte and all caller logit bytes are preserved. These argument checks can run independently of the weights, FP environment and previous cache data. The result assumes a valid mapped stack, executable code and ordinary instruction execution. Context rejection additionally reads the two owner fields. This covers the public preflight errors; an internal cache or shape failure after admission follows a separate reset or panic path.

Ten instruction substitutions each yield a counterexample for the intended property. The native fixture tests fifteen tuples per CPU on both images, including simultaneous guard failures, the last valid token, unsigned extremes, zero capacity and equality at full capacity. It protects a 2 MiB owner/cache/logits mapping with no access for token and output cases and read-only access for context cases. All 60 calls returned with the expected raw GPRs, SIMD registers, NZCV, FPCR and FPSR. [Protected-memory fixture](step_reject_fixture.S) · [Runtime cases](step_reject_vectors.py)

```sh
source scripts/env.sh
python3 proof/model-decoder/check_step_reject.py /path/to/nitro-service --controls
python3 proof/model-decoder/step_reject_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
