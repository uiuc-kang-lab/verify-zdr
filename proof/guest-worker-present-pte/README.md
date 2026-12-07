# Clearing a present 4 KiB worker stack PTE

The pinned Nitro guest kernel writes **zero to the eight-byte page-table entry** for a reached ordinary resident user page and saves the old descriptor in its kernel stack frame. The checked slot is selected by the virtual page address in the exiting worker’s own page tables. This advances the earlier proof, which reached the call to `unmap_page_range` with the stack VMA's exact bounds. The theorem applies to one selected mapping and ends at concrete software state. [Machine receipt](evidence.json) · [Previous kernel memory-release proof](../guest-worker-exit-mm/README.md)

| Native stage | Established on the checked branch |
| --- | --- |
| Initial table walk from `unmap_page_range` | The saved VMA selects its `mm` and root table. Bits 38–30, 29–21 and 20–12 of the virtual address select the three 512-entry levels. The code locks the page-table page and computes the final slot with eight-byte stride. The proof covers both outcomes of the top-level range boundary. |
| A reached ordinary present leaf | The present, user-accessible, nonspecial page descriptor supplies a normal RAM page record. A successful store-exclusive writes eight zero bytes in the same slot just read by load-exclusive. The routine retains that prior 64-bit word and updates the gather bounds to `min(old_start, VA)` and `max(old_end, VA + 4096)`. Failed exclusives can retry with the protected inputs stable. |
| Earlier entries in this 2 MiB table segment | A hole or a cleared, ordinary anonymous noncompound page advances the native cursor by one page and the PTE pointer by eight bytes. The resident continuation checks the reverse-map helper's argument and the original gather-batch append on the available-capacity arm. These steps can repeat until the selected page is reached. |
| Full-address-space TLB gather | At the inspected range-return branch the full-mm flag bypasses the local TLBI loop. The later `arch_tlb_finish_mmu` calls `tlb_flush_mmu_tlbonly`. That helper returns without a TLBI on its full-mm arm for either an empty or nonempty recorded end. This statement is local to these sites. |

The 8,168-byte retired interval intersects two or three 4 KiB pages, depending on the original session stack pointer. Every byte projects to a page contained in the qualified page-aligned VMA. Removing each of those PTEs requires the resident-page theorem’s conditions for the corresponding reached cursor. The full range result alone establishes none of those residency or progress conditions. The original entry proves the first segment walk. For a later 2 MiB segment the caller must reach its matching table and cursor, or supply a separate continuation proof. [Register, address and range proof](page.py)

## Required runtime conditions

The selected machine must run this same guest Image with the layout and ordinary entry conditions of the predecessor. Its VMA, saved `mm`, page-table storage and memory map must remain valid and appropriately separated. The proof requires ordinary three-level descriptors, an uncontended page-table lock, a valid direct-map physical address and a nonspecial present, EL0-accessible 4 KiB RAM descriptor in the selected slot. The leaf is stable during the exclusive sequence apart from the checked update. Page-table construction and live residency in a particular execution remain premises.

The PTE clear and gather update occur before the later reverse-map and release calls. Progress through preceding ordinary resident slots adds conditions on the anonymous, noncompound page, nonnegative adjusted mapcount, a normally returning `page_remove_rmap`, stable live fields and space for the next batch entry. The modeled capacity is at most 512 entries and includes the linked initial local batch. A full batch, a swapped or huge entry, an MMU notifier, or a concurrent remap requires its own path analysis.

A zero software PTE is compatible with a translation already cached on a CPU. Revocation of cached access would additionally require evidence for every relevant CPU’s translation invalidation or ASID lifetime and reuse, the corresponding architecture and synchronization rules, and exclusion of other virtual or physical mappings. The worker stack's bytes after kernel entry, ultimate page release, physical sanitization, restart isolation and safe reuse are open. [TLB call binding](anatomy.py) · [Guest lifecycle assumptions](../../tee/nitro/LIFECYCLE.md)

## Replay

Use the predecessor’s exact public guest Image, Python 3.12, Capstone 5.0.6 and triton-library 1.0.0rc4. The checker statically interprets the kernel with both Z3 and Bitwuzla. It makes no guest syscall.

```sh
python -B proof/guest-worker-present-pte/check.py --kernel "$GUEST_IMAGE" --out /tmp/guest-worker-present-pte.json
cmp /tmp/guest-worker-present-pte.json proof/guest-worker-present-pte/evidence.json
```

A sparse worktree can use `--source-root` to locate the pinned predecessor. Five altered instructions admit counterexamples for the virtual-page index, stored PTE value, saved old descriptor, gather’s upper bound and PTE stride. A sixth control rejects the proposition that the actual full-mm helper must issue a TLBI. [Checker](check.py)
