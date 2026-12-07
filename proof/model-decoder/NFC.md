# Native prompt normalization

The original and inbound-framed AArch64 services call `verified_normalization::normalize` at `0xb3fab0` from the encoder’s BL at `0xb3c4d8`. For any valid Rust input string, scratch-word capacity and output-byte capacity, the checked instruction transitions and source inductions give the production `normalize_model` result. A successful return restores the caller’s SP, X19–X30 and writes the exact UTF-8 result into the output prefix. Bytes after that prefix retain their entry values. [Production model](../../src/tokenizer_normalization.rs) · [Machine checker](check_nfc.py) · [Source induction](nfc_induction.rs) · [Evidence](nfc-evidence.json)

| Native stage | Checked behavior |
| --- | --- |
| UTF-8 and decomposition | Each input iteration reads exactly one scalar’s 1–4 bytes. The Hangul instructions produce the two or three Jamo given by the source quotient and remainders. Other scalars use the linked `single_record` and either the matching 1–4 decomposition words or the original scalar. The complete next decomposition must fit before any of its words are inserted. |
| Canonical ordering | All four compiled copies of the insertion loop use the actual combining-class lookup. A positive class moves left past strictly higher classes. Equal classes retain input order, and class zero appends at the end. Each rightward copy loads the preceding word before storing it into the current cell. |
| Composition | The ordinary loop and its optimized path with a starter in a register obey the same source transition. Both Hangul formulae and the actual stride-three, unsigned lexicographic binary search are checked. A successful composition replaces just the starter, preserves the previous class, and consumes one input word. Appending updates the starter only for class zero. Each write is at or before the word just consumed. |
| UTF-8 publication | The separate first-word path and the general loop each check the next scalar and its complete encoded width before writing. The proof covers arbitrary 32-bit input words at this internal cut, including the surrogate range and words above U+10FFFF. Every successful scalar has exactly the source encoding. |
| Arrays and return | The instruction-level checks cover exact external addresses and store values, the 144-byte normalizer frame and the helper calling convention. The loop indices decrease the remaining input or the active insertion position. The proof carries the saved caller bank through the original RET. |

The incoming ABI uses X0/X1 for the input pointer and byte count, X2/X3 for the mutable scratch pointer and word capacity, X4/X5 for the mutable output pointer and byte capacity, and X8 for the 16-byte Rust result. The nonempty prologue also reads the incoming eight bytes at result offset 8. The proof allows every initial value in this readable return slot. Success writes tag 0 and the byte count at offset 8. A scratch-capacity error writes tag 1, payload 0, and leaves the entire output untouched. An output-capacity error writes tag 1, payload 1, and leaves only the complete preceding encoded scalars in the output. The footprint includes the native writes to inactive result bytes at offset 8 on the error paths. The raw output stage also returns payload 3 for an invalid scalar. [Input](nfc_input.py) · [Insertion loops](nfc_order.py) · [Composition](nfc_compose.py) · [Return](nfc_output.py)

The linker placed the 2,060 decomposition rows at `0xac4659`, 810 combining-class rows at `0xad3389`, and 940 composition rows at `0xad0779`. The checker compares every byte to the tokenizer manifest, checks the sorted keys and checks scalar validity in the value fields. It replays the native scalar searches and decomposition-row accesses from the encoder proof, and proves the separate stride-three pair search on the actual composition table. [Manifest](../../models/tokenizer/manifest.json) · [Native search](nfc_search.py) · [Encoder call site](ENCODE-DRIVER.md)

The premises require ordinary mapped, nonwrapping, valid Rust slices, separated writable arrays/result/stack, readable static tables, little-endian architectural memory with normal unaligned data loads, and normal execution. The machine proof starts with a valid `&str`. The incoming service wrapper and its native validity check are covered separately. The source corollary proves that successful output is itself valid UTF-8. [Input validation](INPUT-UTF8.md) · [Source-to-machine cuts](nfc_pipeline.py)

Each image discharged 173 grouped machine obligations and seven address and progress checks, with 80 symbolic domains shown feasible. A replay of the scalar-search and decomposition dependencies discharged 89 obligations and exhibited 21 feasible domains. All 19 deliberate instruction changes produced semantic counterexamples. The strict source replay covered all 19 new proof obligations and rejected four source mutations.

The independent native comparison made 19,765 complete calls per image and CPU profile. It exercised every Hangul syllable, every decomposition entry, every composition pair, combining marks in different orders, and both capacity errors. It compared the complete result record, scratch and output backing storage, and adjacent canaries. A separate comparison with the manifest’s Hugging Face `tokenizers==0.21.4` NFC implementation covered all 1,112,064 Unicode scalars, all 940 composition pairs, and 87,480 combining-class order cases. General equality with an external Unicode implementation remains a separate claim from the arbitrary-length proof against the production tokenizer model. [Native vectors](nfc_vectors.py) · [External comparison](nfc_reference.py)

```sh
python3 -m pip install capstone==5.0.6
python3 proof/model-decoder/check_nfc.py /path/to/nitro-service --controls
python3 proof/model-decoder/check_nfc_induction.py --verus /path/to/verus --controls
python3 proof/model-decoder/nfc_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
python3 -m pip install tokenizers==0.21.4
python3 proof/model-decoder/nfc_reference.py
```
