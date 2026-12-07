# The linked Rust UTF-8 validator

The original and inbound-framed ARM64 services call the same 624-byte `core::str::from_utf8` at `0xb950c0`. For every normally borrowed byte slice, the validator returns its original pointer and length exactly when the bytes satisfy `vstd::utf8::valid_utf8`. On failure, `valid_up_to` is the length of the longest valid prefix. The validator reports an incomplete final scalar separately from an invalid leading or continuation byte. [Machine checker](check_input_utf8.py) · [Strict Verus proof](input_utf8_induction.rs) · [Pinned evidence](input-utf8-evidence.json)

| Returned value | Native 24-byte result at incoming X8 |
| --- | --- |
| Success | Stores a zero 64-bit tag, the original X0 pointer at byte 8, and the original X1 length at byte 16. This includes an empty input. |
| Invalid scalar | Stores tag 1, the failing scalar's starting index at byte 8, a one-byte option tag 1 at byte 16, and length 1, 2 or 3 at byte 17. An invalid leading or first continuation byte gives length 1. A bad second or third continuation gives length 2 or 3. Bytes 18 through 23 retain their old values. |
| Incomplete scalar | Stores tag 1, the starting index and option tag 0. The inactive byte at offset 17 still receives a concrete store. It is the lead octet when only the lead of a three- or four-byte scalar remains, and otherwise the low byte of the input length. Bytes 18 through 23 retain their old values. |

The seven instruction cutpoints cover the normal entry, index check, lead selection, paired-word ASCII scan, scalar fallback and multibyte classification through each original RET. The 256 linked class-table bytes at `0xadaaff` match the permitted lead classes. Once aligned, the fast path loads two little-endian 64-bit words and tests the 16 high bits. It advances by 16 only if all those bytes are ASCII and the slice contains the full block. The fallback can return to classification at the same index. Each transfer either advances the index or decreases a finite phase determined by the current byte. No transfer passes the end. Data reads stay within the input slice or the linked class table, and stores stay within the result. The leaf preserves SP, LR and all registers outside X9 through X15 and NZCV. [Native semantics](input_utf8_machine.py)

The machine checker translates the production tokenizer's lead and continuation predicates and the same ordered decision function checked by Verus. The Verus scalar lemma relates these predicates to the Unicode scalar range and code-point definitions in vstd. The loop starts with the empty valid prefix, preserves validity on an ASCII run or whole scalar, and establishes an invalid remainder on either error. For every later endpoint the prefix ending there is invalid. The error-detail theorem also identifies which continuation was unacceptable and when all available bytes form a valid but incomplete scalar prefix. The strict harness imports vstd and copies the two production predicate bodies directly. It needs no assumed contract for `core::str::from_utf8`. [Reference binding](input_utf8_spec.py) · [Source replay](check_input_utf8_induction.py) · [Production wrapper](../../src/tokenizer_utf8.rs)

Each ELF passed 121 validity conditions and 22 path witnesses, covering all 156 instructions. Fifteen instruction replacements and one linked table-byte change produced counterexamples to a named postcondition or guard. Eleven strict Verus obligations passed, and four semantic source changes failed. The native fixture placed its input on a read-only page between two inaccessible pages. It checked the raw result, padding, adjacent canaries and original pointer under QEMU `max` and `cortex-a53`, with 9,540 distinct cases per ELF and CPU. The 38,160 executions include every leading byte, varied continuation boundaries, all possible mixed-word lanes, input alignments and truncation exactly at a guard page. [Guarded native comparison](input_utf8_vectors.py)

The proof assumes a normally entered function, an immutable mapped nonwrapping byte slice of length at most `isize::MAX`, the read-only program/table and a separate writable result. The normal ABI returns to the incoming LR. The source-level standard-library assumption remains explicit for other builds. This binary result supplies the actual success/error contract at the call inside the 88-byte tokenizer wrapper. It does not certify input normalization, BPE merges, timing or a deployed image.

```sh
python3 -m pip install capstone==5.0.6
python3 proof/model-decoder/check_input_utf8.py /path/to/nitro-service --controls
python3 proof/model-decoder/check_input_utf8_induction.py --verus /path/to/verus --controls
python3 proof/model-decoder/input_utf8_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
