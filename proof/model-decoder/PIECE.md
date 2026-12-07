# Linked Qwen piece selection

On each pinned service, the encoder calls `piece_len` at `0xb3c760`. Given a nonempty valid UTF-8 slice of at most 131,072 bytes, the linked routine returns the byte count from the production Rust `piece_model`. The count is positive, ends on a UTF-8 boundary and fits the original slice. The routine restores the caller's stack pointer, link and callee-saved registers. Its direct input reads stay within each decoded scalar. Its writes go to its private stack frame. The proof uses readable input and Unicode tables, a valid disjoint stack and the AArch64 calling convention. [Native checker](check_piece.py) · [Source model](../../src/tokenizer_pieces.rs)

The check covers ASCII and Unicode contraction handling, optional prefixes, a single number, letter runs, punctuation with trailing CR/LF, and whitespace. In the whitespace case, the loop retains both the previous byte boundary and the end of the last newline. The verifier connects these byte offsets to the production scalar sequence by induction. It also proves that the delivered byte count satisfies the native encoder's BPE input on each successive ordinary piece and on a BPE error. [Native loop invariants](piece_cuts.py) · [Source induction](piece_fold.rs) · [Encoder](ENCODE-DRIVER.md)

The symbolic executor reads instructions and jump targets at their linked addresses. It checks 18 stages and 289 branch paths, including the original return. Of these, 135 paths are feasible under the stage invariants and abstract Unicode membership flags. The search implementation and the three concrete membership tables are checked separately. Across the selector and its third-character helper the stage graph includes 539 instructions. The remaining three instructions form the empty-input panic stub, which the encoder's call guard excludes. The machine check trusts the project AArch64 semantics, Capstone, Z3 and the ELF loader. Verus checks the source composition separately. [Instruction semantics](piece_machine.py) · [Replay receipt](piece-evidence.json)

The runtime qualification executes 67,121 distinct valid slices from the original linked bytes on each image and each of two QEMU CPU profiles. It places every slice first against one guard page, then against the other, with read-only input for each native call. The cases include production Unicode range boundaries, contractions, all one- through four-scalar sequences over the fixture alphabet and slices at the service's maximum length. The four profiles agree with an independent table evaluator on all 536,968 returned byte counts. [Fixture](piece_fixture.S) · [Corpus and oracle](piece_vectors.py)

## Reproduction

Run the first two commands with each pinned ELF. The receipt records the tool versions, image identities, source hashes and all five raw report hashes.

```sh
python3 proof/model-decoder/check_piece.py "$ELF" --solver "$Z3" --controls
python3 proof/model-decoder/piece_vectors.py "$ELF" --clang "$CLANG" --lld "$LLD" --qemu "$QEMU"
python3 proof/model-decoder/check_piece_fold.py --verus "$VERUS" --controls
```
