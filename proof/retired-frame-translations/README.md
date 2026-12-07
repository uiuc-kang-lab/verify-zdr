# User translations after a worker frame retires

For a named physical frame and a chosen set of virtual pages, the Verus theorem excludes both a cached user translation and a successful user page walk to the frame, on every modeled CPU at every prefix of an admitted execution. CPUs may park indefinitely. A CPU may enter a different hardware ASID with a stale non-global entry still present. Entering the retired ASID requires completed invalidation on that CPU. The proof recovers the CPU's own earlier invalidation event when a stopped prefix ends with that ASID active. [Translation model and theorem](translations.rs) · [Verification receipt](evidence.json)

The selected guest supplies two conditional machine facts. Its ordinary last-user path clears a reached resident page's PTE. After a completed serialized ASID rollover, an eligible CPU can issue local VMALLE1 and the accompanying barriers before installing the incoming user context. The low hardware ASID may be reused across generations. The architecture must realize the local invalidation used by the model. The kernel also has a distinct fast path that issues no local invalidation. [Resident PTE](../guest-worker-present-pte/README.md) · [Guest context switch](../guest-worker-context-switch/README.md)

## Initial state and events

The initial state is in one VMID and one stage-1 translation regime. The retired frame is absent from the watched pages of all admitted user page tables. For those pages, every retained TLB entry to that frame is non-global and tagged with the former hardware ASID. Every participating CPU is either outside user mode or running a different ASID. The initial state gives each CPU zero prior invalidation credit.

An execution interleaves user entry, parking, CPU-local invalidation, arbitrary eviction, page walks, PTE installation and unmapping. Newly installed mappings of a watched page must keep the retired frame inaccessible until disposition. A walk fills from the currently published page table. This relies on the page-table publication and barrier model, including exclusion of stale in-flight refills. A lookup may use any matching entry, including a global entry, or its current page table.

The proof can be instantiated for one virtual page, all affected stack pages, or all virtual addresses. A whole-frame claim requires checking every alias in the selected translation regime, including the initial TLBs and incoming page tables. The single resident PTE result cannot establish that premise. Actual CPU histories, stage-2 mappings, DMA, privileged reads and physical disposal require platform evidence. The model permits an inaccessible frame to remain resident indefinitely.

The two-CPU witnesses show where each premise matters. After CPU 0 flushes, CPU 1 can still use a distinct ASID with an old entry in its TLB. Allowing CPU 1 to reuse the old tag immediately would admit a cached translation. Installing an ordinary mapping to the retired frame admits a page walk, and an initial global entry can match a distinct tag. These are symbolic model states. [Verifier and controls](check.py)

## Replay

From the repository root:

```sh
source scripts/env.sh
python3 -B proof/retired-frame-translations/check.py --check
```
