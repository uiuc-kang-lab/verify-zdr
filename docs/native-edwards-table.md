# Native Edwards table construction

Dalek's fixed-base scalar multiplier builds eight projective Niels representatives, one for each of the first eight multiples of its input point. Its signed-digit selector reads the resulting 1,280-byte table. The builder is a 1,260-byte AArch64 routine at `0xb46b08` in the linked candidate ELF with SHA-256 `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d`. The coordinate order is `(Y+X, Y−X, Z, 2dT)`. Each coordinate occupies five little-endian 64-bit words.

| Instructions covered | HOL Light result |
| --- | --- |
| Table entry through the first multiplication return at offset 240 | The routine saves its caller's registers, derives the first Niels representative and executes the linked 166-instruction field multiplication to compute `2dT`. The proof binds the 40-byte radix-51 representation of `2d` at `0xad4fe8`. |
| Offsets 240 through 776 | The next 134 instructions initialize all eight stack rows. Each row contains all 20 words of that first Niels representative. |
| Offsets 776 through 800 | The actual call into the 628-byte extended Edwards addition takes the original point and the preceding table row. It returns a completed point in the 160-byte scratch buffer. |
| Offsets 800 through the loop branch at 1208 | One machine theorem runs four linked multiplications to convert the completed point to extended coordinates, a fifth linked multiplication for the Niels coordinate `2dT`, and all ten 128-bit stores for the new row. The branch at offset 1208 returns to offset 776 for indices zero through five and falls through at index six. |
| Offsets 1212 through the return to the caller | The builder calls the linked 396-byte `memcpy` at `0xb8d220`, transfers all 160 words to the caller's aligned destination, restores the saved general-purpose registers and stack pointer, and returns to the saved program counter. |

The initialization theorem also preserves the input and output pointers and all twelve register spill slots. A representation lemma relates the ten vector stores in each table row to the four five-limb fields read by the next native addition.

The standalone copy theorem follows the actual long-input prologue, 18 loop iterations and the final 112-byte copy. Its postcondition also exposes the eight rows in the representation required by the signed selector. The machine theorems require the bound images, aligned stack and copy destination, separated live buffers and their stated limb ranges. The verifier records the exact source files, instruction images and the HOL Light axiom inventory in its receipt.

The independent emulator check runs the complete production builder. It uses the identity and the first 17 multiples of the linked Edwards25519 basepoint, independently scales each projective input, and compares every returned row with affine Edwards addition modulo 2²⁵⁵−19. It also checks the limb bounds used by the signed selector. This gives 18 native calls and 144 independently checked projective Niels representatives.

Run both checks from the repository root.

```sh
python3 experiments/static-sha256/check_edwards_table.py candidate.elf --tools /path/to/pinned-tools
python3 experiments/static-sha256/check_edwards_table_vectors.py candidate.elf
```

`CANDIDATE_EDWARDS_TABLE_SEVEN` executes the seven native loop iterations with counters zero through six. Each iteration preserves every preceding 160-byte row, the input and all caller spill slots. The last branch reaches offset 1212 with all eight multiples in memory.

`CANDIDATE_EDWARDS_TABLE_ABI` covers the constructor from entry through return to its saved link register. For every extended input with five limbs per coordinate below 2⁵², it delivers exactly 160 words to the public destination, restores the caller's stack and callee-saved registers, and bounds all eight rows for the signed selector. Its geometry requires the 1,888-byte local frame, the 576-byte callee scratch and the 1,280-byte destination to be disjoint from each other and from the live code, constant and input ranges. `EDWARDS_TABLE_MULTIPLES` identifies each row's four residues with the Niels representation obtained by repeated projective Edwards addition using the linked curve coefficient. For a curve point P, the rows represent P through 8P.

The enclosing scalar multiplier's first 12 instructions reach this constructor with the public table destination at its local stack pointer. The remaining fixed-base work includes composing that return with signed radix-16 digit processing, all 63 lower windows and the final projection. [Group arithmetic](native-edwards-group.md) · [Fixed-base entry and projection](native-edwards-setter.md)
