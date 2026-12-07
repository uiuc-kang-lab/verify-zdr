# Returning a retired worker page to the allocator

The measured guest can put a retired worker stack frame back on the current CPU’s free-page list when its final counted reference drops. On a later order-zero allocation that selects the same intact hot list, the allocator returns that exact frame to the private anonymous fault path. The fault passes its kernel linear-map address to the real page-clearing routine. This connects one concrete allocator path between the earlier PTE removal and the later zero-before-publication proof. [Native trace](release.py) · [Evidence](evidence.json)

| Last point reached | Native consequence |
| --- | --- |
| The worker’s resident PTE is cleared | The starting virtual page contains a symbolic byte of the 8,168-byte interval relative to the native close stack pointer. The guest resolves the old descriptor’s PFN into its 64-byte page metadata record, clears the original PTE, records its old value and appends the same page pointer to the gather. |
| The singleton local batch reaches `tlb_finish_mmu` | The full-mm TLB-only helper returns, and the original batch passes its actual entry array to `free_pages_and_swap_cache` and `release_pages`. A successful atomic decrement writes the reference count minus one. A failed store-exclusive can retry with stable protected state. |
| A reference survives | For an initial reference count from 2 through the largest positive signed 32-bit count, the page stays off the release list, its remaining count is positive, and the original free-list head and occupancy stay unchanged. The gather consumes its entry. |
| The final reference drops | For a normal active or inactive anonymous LRU page, the guest removes the page from its LRU, uncharges the list and calls `free_hot_cold_page` with the original page. On the below-threshold arm, the same metadata record becomes the new hot-list head for this CPU, zone and pageblock migration type. Its count is zero and the free-list occupancy increases by one. The original worker PTE remains zero. |
| A later admitted allocator call chooses that same head | The original `get_page_from_freelist` removes the actual head, lowers the occupancy, restores the page reference count to one and returns that page. Normal returns through `__alloc_pages_nodemask` and `alloc_pages_vma` pass this pointer to the anonymous fault, which computes the linear-map alias of the original physical frame. The old PTE stays zero. |
| The later fault reaches its clear | The trace ends at entry to `__cpu_clear_user_page` with that alias and the later fault’s own VA. The separately checked continuation establishes whole-page zeroing and non-global publication under its successful allocation, charge, stable-slot, architectural DC ZVA and absence-of-interfering-writes premises. An occupied PTE can still stop publication. [Anonymous fault continuation](../guest-worker-anonymous-pte/README.md) |

The release proof starts at the resident cursor of the prior page-table walk. It connects the same symbolic PTE, page pointer, batch entry and linked lists in one machine memory. At the two temporal gaps it requires that the observed later call really reaches the selected machine cut with the stated intact memory and saved caller frames. The checker takes the allocator result from the list installed by the release instructions and checks it unchanged through three returns. [Resident PTE proof](../guest-worker-present-pte/README.md)

The guest’s own direct stores up to entry into the later page-clear routine target stack, PTE, gather, page metadata, LRU, allocator, per-CPU accounting or task bookkeeping. The check classifies the write targets for every instruction prefix of these traces. An assertion about unchanged data through an omitted helper, interrupt or gap additionally needs appropriate separation in physical memory and noninterference. A prefix ending at the free-list insertion has no clearing or publication credit. A stopped call supplies no later progress.

## Runtime conditions

The qualified source VMA and gather belong to the worker’s mm, and the selected cursor addresses its ordinary, resident, private, noncompound anonymous page. The proof follows a full-mm **singleton local gather** with room for its first entry, no linked extension or deferred table-free list, and a last mapping already removed by the reverse-map helper. The ordinary helpers return with their scoped effects. This includes the final mapcount from `page_remove_rmap`, stable references during the modeled exclusive sequence, the local LRU drain, accounting updates and uncharge. A runtime trace must establish this batch state. Other batch shapes remain open.

The successful free path covers node zero and zone zero, a valid normally linked active or inactive LRU, ordinary nonswapped private backing, migration type 0, 1 or 2, a nonempty current-CPU list and a count below the drain threshold after insertion. The later allocation must reach the eligible zonelist and order-zero hot-head path on the same CPU with the same migration type, list untouched in the interim, valid outer calls and an intact call stack. Both sides require stable, appropriately separated metadata and the ordinary unpatched instructions. The proof checks native return propagation from the allocator cut to the fault. Upstream scheduling, placement and the fact of any actual reuse remain runtime conditions.

Pinned references exclude allocator placement on this path. Other mappings or stale TLBs, concurrent users, DMA, stage-2 access, other CPUs, general allocator routes, crash or restart behavior, physical zeroization and safe universal reassignment need separate evidence. [Translation lifetime assumptions](../retired-frame-translations/README.md)

## Replay

Use Python 3.12 with Capstone 5.0.6, triton-library 1.0.0rc4 and the public guest Image named in the receipt. Both Z3 and Bitwuzla check all six traces. Seven independent instruction changes must produce semantic counterexamples.

```sh
python3 -B proof/guest-worker-page-release/check.py --kernel "$GUEST_IMAGE" --out /tmp/worker-page-release.json
cmp /tmp/worker-page-release.json proof/guest-worker-page-release/evidence.json
```

A sparse worktree can supply the pinned predecessor files via `--source-root`. All checks treat the guest Image as data.
