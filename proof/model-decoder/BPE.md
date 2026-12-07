# Native byte-pair encoding for a complete input piece

On the original and inbound-framed ARM64 service images, the normal `verified_bpe::bpe` call at `0xb3bbc4` produces the production `bpe_model(bytes, scratch_capacity, output_capacity)` for arbitrary legal slice lengths. The encoder reaches it via the BL at `0xb3c790`. On success the caller receives the reduced token count and exactly that many token IDs. Every later output word retains its entry value. Both capacity errors preserve the complete output slice. [Production model](../../src/tokenizer_bpe.rs) · [Machine checker](check_bpe.py) · [Strict Verus induction](bpe_induction.rs) · [Evidence](bpe-evidence.json)

| Part of the linked execution | Verified effect |
| --- | --- |
| Normal entry and initial byte lookup | If scratch has fewer words than the input has bytes, the function immediately returns `ScratchTooSmall`. Otherwise it initializes each live scratch word from the corresponding input byte's table entry. The four-byte loop and the scalar tail have the same value relation. An empty piece succeeds with zero tokens. |
| Binary search at `0xb3bfc4` | For two arbitrary 32-bit token IDs, the actual stride-four call uses the same midpoint, little-endian key words and unsigned lexicographic ordering as `pair_search`. Each miss discards the appropriate half of the remaining interval. A match returns `Some(4 * row)`, the word offset used by the caller. |
| Adjacent-pair scan | Each round samples exactly the current neighbors. A strictly lower rank replaces the saved candidate and captures its left index and merged token. An equal rank retains the earlier candidate. The initial rank is `u32::MAX`. If no candidate improves it, the current token sequence is stable. |
| In-place merge | The selected left word is replaced by the merged token. Subsequent words shift one position left. In a vector iteration both 16-byte loads precede both stores, allowing their source and destination to overlap. Scalar and eight-word iterations satisfy the same sequence invariant. Each completed merge decreases the live length by one. |
| Bounded publication and original RET | If the reduced length exceeds the output capacity the function returns `OutputTooSmall`. Otherwise the scalar and vector stores copy exactly the live scratch prefix into the separate output slice. The original stack pointer, LR and X19–X29 are restored. |

The incoming arguments are X0/X1 for the input byte slice, X2/X3 for scratch words, X4/X5 for output words and X8 for the 16-byte result. Success writes tag byte zero and the 64-bit word count at offset 8. Errors write tag byte one and a second byte of zero for `ScratchTooSmall` or two for `OutputTooSmall`. Other result bytes retain their prior values. A short-output error is discovered after scratch has been initialized and reduced. [Entry and initialization](bpe_init.py) · [Merge selection](bpe_scan.py) · [Compaction](bpe_compact.py) · [Publication](bpe_publish.py)

The checker binds all 1,024 bytes of the initial ID table at `0x9400a0` and all 2,422,192 bytes of the merge table at `0x6f0af0` in each ELF to the tokenizer manifest. The byte IDs permute 0 through 255. The 151,387 merge keys are strictly sorted. Their ranks are distinct, span 0 through 151,386, and their input/output IDs fit the base vocabulary. Equal ranks can still occur while scanning the same pair at different positions. [Table manifest](../../models/tokenizer/manifest.json) · [Linked pair search](bpe_pair.py)

The machine checker follows 226 instructions in the BPE routine and 73 in the pair-search routine. These are the normal reachable instructions with the linked tables, stride four and valid Rust memory regions. The decoded guards exclude the remaining panic, wrong-stride and inconsistent-key paths. The proof checks the exact external load and store addresses at the instruction boundaries and the private 176- and 16-byte frames. For the overlapping shift plan, a second solver encoding uses bounded integers, reduction modulo the machine word width and low-bit extraction to preserve ARM's wrapping arithmetic. The Verus lemmas connect these transitions to the actual `initial`, `best`, `merged`, `reduced`, `pair_search` and `bpe_model` definitions, including a decreasing trajectory of arbitrary length. [ARM semantics](bpe_machine.py) · [Access checks](bpe_footprint.py) · [Modular arithmetic](bpe_word_arithmetic.py)

Each image discharged 308 semantic machine obligations and five address bounds. All 56 checked path domains have a witness. Twenty instruction mutations produced counterexamples. Strict Verus verified 146 obligations, including 15 lemmas for this proof. Four semantic source changes failed verification.

The ordinary memory premises require separate, mapped, nonwrapping immutable input/table and writable scratch/output/result/stack regions, alignment appropriate for the Rust borrows and a normal architectural return. The model is the checked production BPE using the pinned public tables. Selecting the normalized input piece, full third-party tokenizer equivalence and the deployed image have their own proof obligations.

Each ELF and each of two QEMU CPU profiles ran 12,572 whole BPE calls. The comparison covered 978 cases with a real repeated-pair rank tie and 1,360 cases with overlapping SIMD compaction. It checked the raw result, all 128 backing words of each work/output area and adjacent canaries, including untouched storage after a short-output error. A separate native search compared all 151,387 present keys and one missing key in each of the 132,924 nonempty unsigned key gaps. The inactive payload register of a failed optional search is ignored. [Native comparisons](bpe_vectors.py)

```sh
python3 -m pip install capstone==5.0.6
python3 proof/model-decoder/check_bpe.py /path/to/nitro-service --controls
python3 proof/model-decoder/check_bpe_induction.py --verus /path/to/verus --controls
python3 proof/model-decoder/bpe_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
