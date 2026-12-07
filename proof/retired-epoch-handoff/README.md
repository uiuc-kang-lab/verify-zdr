# Reassigning the retired decoder stack interval

The checked policy keeps the retired decoder interval in its protected epoch until **every intersected page** has a qualifying disposition. On the two selected services the interval is 8,168 bytes, from 11,016 bytes below the connected-close stack pointer through the byte 2,849 below it. Depending on stack alignment it intersects two or three 4 KiB pages. Even an eight-byte edge can keep the entire interval pending. [Evidence](evidence.json)

The executable `ledger::check` takes a reached event prefix, the stack pointer, original epoch and owner, destination principal, and an untrusted certificate of event indices for each virtual page. It derives the page count and addresses from the interval. It rejects missing rows, a second physical frame reported for the same retired address in this epoch, a wrong frame or allocation incarnation, and indices beyond the stop. Two retired addresses with the same PFN can use one final release and clear. In this case each address must still supply its own original removal before or at the removal that supplied the final singleton batch. [Ledger](ledger.rs)

| Reached milestone | Credit |
| --- | --- |
| Cancellation reaches the first exit-group syscall entry | Establishes the beginning of the selected cancellation route. The reference receipt records no additional zero bytes in this interval at that cut. |
| Original resident page is removed | Identifies the old virtual page, physical frame and batch. A surviving counted reference consumes that singleton disposition without freeing the page. |
| Final counted reference drops and the hot free list receives the original page | Supplies the required final release for that batch. The bytes can still retain private data. |
| The selected subsequent allocation returns that PFN | Binds the allocation incarnation and destination. Reaching clear entry, or an incomplete clear, leaves the row pending. |
| The whole-page clear returns | Qualifies the source bytes only when the architecture and noninterference conditions apply. A later same-frame write or allocation, even for another epoch, invalidates the candidate. An observation gap invalidates the entire candidate. |

The native producer receipts describe conditional paths. The deployment must bind the actual service, kernel, worker, epoch, address-space lineage, original PTE, unique batch identity, allocation incarnation, frame, destination and completion to the event fields. The candidate takes a complete interval inventory. An unreported copy, migration or reuse cannot supply that premise. The logical event stream is passive. It does not run the guest, release a page or collect a live observation. [Cancellation](../cancelled-worker-lifetime/README.md) · [Selected page release](../guest-worker-page-release/README.md) · [Page clear](../guest-worker-anonymous-pte/README.md)

## Access before handoff

The proof joins the native milestones and architectural translation events in one time-ordered tape. From immediately after the source removal through the pre-handoff cut, it applies the earlier `all_cpus_after_stop` theorem for the row's PFN and **all 134,217,728 possible user pages** of the 39-bit stage-1 translation regime. In each slot the translation event follows the native milestone. The initial state, old hardware ASID, non-global TLB origins, actual page tables, no stale refill and legitimate local invalidation have to match that cut. The hardware theorem applies to every participating CPU at every interleaving prefix in that suffix. This horizon ends before a new principal's authorized mapping is published. [Composed theorem](alias.rs) · [Translation model](../retired-frame-translations/README.md)

`alias::release_at_cut` gives the exact original event indices for an arbitrary byte in the interval. Each witness is strictly before the supplied stop. `ledger::hold_without_clear` rules out a candidate when any covered byte's physical frame did not receive a completed clear in that prefix. `alias::parked_witness` constructs a two-CPU admissible model for each accepted candidate with a quiet architectural history. The compiled examples exercise both services' pinned interval, exit milestone and page size across all 256 aligned stack residues and three frame-identity patterns. Frame numbers, epochs and tickets in those examples are public test data. [Compiled examples](vectors.rs)

The full authorization predicate additionally requires faithful observations, complete inventory and translation coverage, hardware ordering, custody of privileged, other-VMID and DMA accesses, and independent disposition of all other private epoch material. A stage-1-inaccessible page can remain protected indefinitely with old bytes intact. A stopped run may never reach a clear. The theorem supplies a conditional admission rule for this interval. Deployment-wide safe reassignment, a physical erase and an observed reallocation still require external evidence.

## Replay

With the Verus and Rust toolchain selected by the translation receipt, run the checker from the repository root. It verifies the unmodified predecessor and both new modules together, compiles and runs the checker, then requires semantic failure of the strict whole-crate check for each mutation. The default command compares the result with the frozen receipt.

```sh
python3 -B proof/retired-epoch-handoff/check.py --verus "$ZDR_VERUS"
```

A sparse checkout can supply the predecessor checkout with `--sources`. Use `--out` to write an independent receipt.
