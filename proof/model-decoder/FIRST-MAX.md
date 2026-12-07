# Native generation token selection

For any immutable vocabulary-sized array of binary32 words, the linked `generation_verified::first_max` at `0xb3b708` returns the index of the earliest numerically maximal word if every score is finite. If any input is an infinity or NaN, it returns `NonFiniteLogit`. This holds on both recorded ARM64 service binaries. The cutoff is 151,936 inputs, or 607,744 bytes. [Source choice definition](../../src/generation_verified.rs) · [Native proof](check_first_max.py) · [Receipts](first-max-evidence.json)

| At the original caller | Finite scores | A nonfinite score |
| --- | --- | --- |
| Raw X0 at the RET | `(index << 32) \| 0xa00` | `0xa01` |
| Actual interpretation after `BL` at `0xb0df9c` | With output room, extracts the index into X27 and writes that 32-bit word at `output[written]` | Takes the low-bit error branch at `0xb0dfa0`, extracts payload 10 and reaches `0xb0ddfc` |
| Public score memory | Unchanged | Unchanged |

The two actual `Decoder::step` call sites load the logits destination from the same saved caller slot at `SP + 16` used as the selector input. All three pass length 151,936. The selector itself makes no calls, writes no memory and restores control to the incoming X30. X1–X7, X16–X30 and SP are preserved. Its normal preconditions are mapped immutable scores, nonwrapping addresses, executable code and an ordinary return link. The two caller snippets assume the same saved logits slot is live and the output pointer is valid on the store path. [Linked call cuts](first_max_cuts.py) · [ELF bindings](first-max-layout.json)

The first loop inspects each word's exponent and returns on the first all-ones exponent, including either infinity and every NaN payload. On passing that scan, the second loop keeps the best unsigned order key and index for the prefix read so far. Positive words set the key's high bit, negative nonzero words complement all bits, and both zeros produce the same key. A strict unsigned improvement updates the winner, preserving the first index on every tie. Each load uses the original base and the current index times four, and each continuing iteration strictly decreases the remaining count. The bit-vector and floating-point solver checks prove key comparison and equality agree with IEEE `fp.lt` and `fp.eq` for every finite pair, including signed zeros and subnormals. All computation here uses integer instructions, so flush-to-zero and floating-point rounding modes do not affect the choice. [Decoded integer operations](first_max_machine.py) · [Binary32 ordering laws](first_max_fp.smt2)

A strict Verus replay extracts the original `score_key`, `is_first_max`, `choice` and uniqueness definitions and verifies the scan, rank and earliest-winner induction. The proofs use the same finite-word and order-key interpretation as the machine cuts. Capstone's AArch64 instruction decoder and the project-specific transfer semantics remain part of the machine proof's trusted implementation. [Prefix induction](first_max_induction.rs) · [Strict replay](first_max_source.py)

On each ELF, 105 machine obligations and five address-geometry obligations were proved, and ten native path conditions were shown satisfiable. Sixteen real instruction substitutions, three source induction changes and two incorrect binary32 comparisons yield their expected failures or counterexamples. QEMU ran fifteen complete vocabulary arrays at two guard-page alignments with distinct flush-to-zero settings, on two CPU profiles and both service binaries. The 120 calls cover signed-zero order, duplicate maxima, negative scores, subnormals, infinities and signaling and quiet NaNs at early and late indices. A separate numeric oracle checked the exact returned register word, and the fixture checked preserved GPRs, stack, return link and FPCR on every call. [QEMU cases](first_max_vectors.py) · [Guard-page runner](first_max_fixture.S)

```sh
source scripts/env.sh
python3 -m pip install capstone==5.0.6
python3 proof/model-decoder/check_first_max.py /path/to/nitro-service --controls
python3 proof/model-decoder/first_max_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```

After the token store, the linked caller checks EOS and both limits, publishes completion or polls and advances to the next decoder step. [Native generation stopping decisions](GENERATION-EMISSION.md)
