# Clearing a frame reclaimed from the cancelled worker

On a qualified last-reference and subsequent allocation path, the selected kernel returns to the original anonymous fault after clearing the **same 4 KiB physical frame** previously mapped by the worker. Every byte has architectural value zero at that cut under the specified DC ZVA and memory conditions, for arbitrary contents at entry to the clear. The source PTE is still zero and the reacquired page has reference count one. This result ends before publication of a successor PTE. [Proof](continuation.py) · [Evidence](evidence.json)

The earlier allocator proof stopped at the call to `__cpu_clear_user_page`; the earlier publication proof started with its own allocation result. Here the original resident PTE, singleton gather, last-reference decrement, local hot-list insertion and removal, saved allocator returns, clear call, clearing loop and wrapper return belong to a single symbolic machine state. The final store targets in the original PTE-to-allocation trace remain classified as metadata. The wrapper's new stack traffic is included. DC ZVA’s effect on an arbitrary byte is modeled separately by its architectural rule. The machine trace takes the actual allocator result and returns to the instruction at image offset `0x147ff8`. Both the active and inactive anonymous LRU paths are covered. [Allocator and original PTE](../guest-worker-page-release/README.md) · [Independent publication conditions](../guest-worker-anonymous-pte/README.md)

## What a stopped clear has accomplished

For a supported block size B and a stop after K completed zero-by-address operations, precisely the byte offsets below K × B have been covered by the clear. Those bytes are zero. Higher byte offsets keep their clear-entry values under the noninterference condition. The induction checks the actual cursor increment and loop branch, along with the effect of the selected DC ZVA operand, for every byte and every possible loop iteration. At the last iteration it resumes the reached wrapper context, restores its original saved link and stack, and returns to the fault caller. The two native trace step counts in the receipt summarize repeated loop iterations by this induction.

The two worker ELFs locate the public saved return word at [SP−3144, SP−3136). The proof selects its resident VA from the original SP, derives the frame from that PTE, and obtains the byte offset from the same page in the direct map. The frame’s initial word at clear entry can be arbitrary. If the earlier public value `54 4c b4 00 00 00 00 00` is still present, the first ZVA covering its low three bytes makes the whole word zero. The caller’s 16-byte stack alignment always places those three in one ZVA block. At the four-byte block size the following block covers the remaining four bytes. After the entire clear, all eight are zero for any initial value. [Native cancellation word and its qualified receipt arms](../cancelled-worker-return-word/README.md)

| ZVA block size | Blocks per page | First completed block after which the known word is all zero, across stack alignments | First completed block after which all eight bytes have been cleared, for arbitrary initial contents |
| --- | ---: | ---: | ---: |
| 4 bytes | 1,024 | 3–1,023 | 4–1,024 |
| 64 bytes | 64 | 1–64 | 1–64 |
| 2,048 bytes | 2 | 1–2 | 1–2 |

The exhaustive census covers all ten powers of two from 4 to 2,048 bytes, 256 possible aligned SP residues, and every completed-operation prefix including zero. It counts 526,336 combinations per release profile. In 260,352 of them the known word has become zero while the page clear is incomplete. These counts describe geometry. They supply no probability of any deployment state or allocation. A custody grant still needs the completed clears for all its registered frames and its independent access conditions. [Interleaved custody](../interleaved-epoch-custody/README.md)

## Conditions and horizon

The exit request must belong to the same worker and mm, and the original word’s ordinary resident anonymous PTE must reach the checked removal. The stable full-mm singleton batch, final counted reference, ordinary page metadata, returning helpers, same CPU, zone, migration type and intact hot head all carry forward from the allocator proof. At the temporal gaps, the later invocation must actually reach the stated cut with the required live objects intact. The upper five zeros and low three nonzero bytes can be carried from userspace to clear entry only when the earlier qualified userspace path and physical separation from metadata, helper writes, interrupts and other possible intervening writes are established. The all-zero result after the full clear is independent of that earlier word.

DC ZVA must be usable at the measured block size on normally mapped, writable cacheable memory and have its architectural zeroing effect. The byte-level claims require a stable mapping and no interfering writes over the claimed horizon. A stopped prefix can end before allocation, during clearing or before a later PTE is installed. The paper trail contains no observation of deployed cancellation or reallocation. Custody of copies, DMA, other VMIDs, remaining translations and other pages of the epoch still requires separate evidence. Physical erasure and secret survival remain outside this result.

## Replay

Use Python 3.12, Capstone 5.0.6, triton-library 1.0.0rc4 with Z3 and Bitwuzla, and the pinned ARM64 guest Image. The checker reads the Image without running a guest. Both solvers check the positive machine traces and the induction over arbitrary initial byte values. Three independent instruction substitutions must fail their semantic conclusions. From the repository root run

```sh
python -B proof/guest-worker-reused-frame-clear/check.py --kernel "$GUEST_IMAGE"
```

A sparse worktree accepts `--sources` for the frozen prerequisites. `--out` writes a separate receipt.
