# Native UTF-8 repair at a token boundary

The two selected service ELFs implement the tokenizer's source byte transition for every input octet and every valid saved UTF-8 prefix of zero to three bytes. The proof compares all four bytes of the decoder's pending buffer, its length, all six scratch output bytes, and the emission count. This includes the zero-filled suffixes and the six-output-byte case when both an incomplete prefix and the new byte need replacement. [Source model](../../src/tokenizer_decode.rs) · [Symbolic checker](check_utf8_byte_step.py) · [Evidence](utf8-byte-evidence.json)

| Machine cut | Result |
| --- | --- |
| Nonempty token span at `0xb3d8fc` to the byte header | The real setup loads the pending count, calculates the input and scratch pointers, initializes the loop indices, and supplies every constant used by the byte transition. |
| Byte header at `0xb3d964` | X13 + X11 addresses the input byte, X0 is the pending count, X20 addresses the decoder, X21 holds output capacity, and X10 holds the used count. The checker explores an acyclic 119-instruction control-flow graph. |
| Append at `0xb3db20` | X0 and the stored count equal the new pending length. X7 equals the exact emitted length, which fits in the remaining capacity. The six local bytes begin at SP + 8. |
| Loop advance at `0xb3d954` | X7 is zero and the updated active prefix awaits a further continuation. |
| Insufficient capacity at `0xb3dbc4` | This branch occurs exactly when the emitted length exceeds capacity minus used. Output and result memory still have their entry values at this cut. Whole-function executions independently check the subsequent error return and output clear. |

The input domain requires a valid zero-padded pending buffer, a nonempty token span of at most 128 bytes, an in-range byte index, and a used count no greater than capacity. The private 96-byte stack frame is 16-byte aligned. The decoder, output, result, stack, token span and linked instruction range occupy separate nonwrapping regions. The checker proves the bounds panic unreachable and confines writes to the decoder count, the four pending bytes and the six scratch bytes. X1–X6, X9–X22, X24–X30 and SP retain their values across the byte transition. [Machine semantics](utf8_byte_machine.py)

The checker translates the bodies of the five Verus specifications for replacement, width, continuation, initial lead classification and the byte step directly from the source. Small naturals use 64-bit unsigned values. Each sequence has a length and six octets. The longest concatenation is two three-byte replacement sequences. The native proof uses Capstone's AArch64 operand decoding, the included integer and memory semantics, and Z3. It covers a single byte within `TextDecoder::push`. Table lookup, byte-loop induction and the service's final text response are separate obligations. [Source translator](utf8_byte_source.py)

Each linked push also ran from 27 initial decoder states with all 256 next-byte values. The fixtures vary output capacity through zero, the required capacity, one byte short and six bytes, collapsing duplicate cases. They check each returned result record, saved decoder byte, output byte and adjacent canary. This gives 25,416 cases on each of two CPU profiles for each ELF. The independent Python oracle uses strict final UTF-8 decoding to identify suffixes that can still form a scalar. An `ED A0` prefix is already invalid and emits two replacements immediately, which matters when capacity is limited. [Runtime comparison](utf8_push_vectors.py)

```sh
python3 -m pip install capstone==5.0.6
python3 proof/model-decoder/check_utf8_byte_step.py /path/to/nitro-service --controls
python3 proof/model-decoder/utf8_push_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
