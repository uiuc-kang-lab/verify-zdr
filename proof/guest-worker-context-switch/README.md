# Local ASID rollover before a different user address space runs

In the pinned public guest kernel, the first eligible activation of a different ordinary user address space on a CPU armed by a completed, serialized ASID rollover issues **local `TLBI VMALLE1` between `DSB NSHST` and `DSB NSH; ISB`**. Only afterwards does the switch write the incoming hardware ASID and page-table root. This is one way a CPU can invalidate a previously cached worker translation after the software PTE was cleared. It requires that the selected CPU was in the rollover's possible-CPU mask and that the same guest translation regime remains in effect. The proof checks the kernel instructions and register arguments. The architectural effects of TLBI, barriers and system-register writes are hardware premises. [Native evidence](evidence.json) · [Earlier worker PTE and TLB cuts](../guest-worker-present-pte/README.md)

| Ordinary case | Checked behavior |
| --- | --- |
| Completed rollover | The generation advances by the hardware ASID range. The kernel visits the possible CPUs below `nr_cpu_ids`, exchanges each active token for zero, and reserves the corresponding even/odd pair. If the old active token was already zero, it retains the previous reservation. It sets both 64-bit pending words to all ones. |
| First activation on an armed CPU | A zero old active token forces the locked path even if the incoming context already belongs to the new generation. The native atomic bit operation clears the bit for this exact CPU and returns its old value. A set bit forces the ordered local invalidation before either ordinary call to `cpu_do_switch_mm`. |
| Fresh incoming address space | In the checked successful first-free-candidate allocation, the real bitmap search selects that candidate, marks it and constructs the new context from the generation and twice the slot number. Its even/odd pair differs from every pair still marked as reserved. The new context then follows the same pending-CPU gate. |
| Previously active CPU with a current-generation incoming context | The lockless exchange can continue without checking the pending mask or issuing TLBI. A locked path with a clear pending bit also continues without TLBI. A distinct task switch alone therefore cannot establish a flush. |

The starting scheduler cut selects the new task’s `mm` and the outgoing worker’s `active_mm`. The outgoing worker’s userspace `mm` is null from the qualified exit path. The incoming address space must differ from the outgoing active address space and from the kernel's initial address space. After hardware context installation, the scheduler clears the outgoing task’s `active_mm`, puts that same pointer into its runqueue for deferred release, and calls `__switch_to` with the two original task objects. [Earlier task detachment](../guest-worker-exit-mm/README.md) · [Native scheduler and register transfer](switching.py)

## What is proved from the Image

The replay checks all paths of the linked possible-CPU bit scan over 128 entries. The return is the first set bit at or after the supplied start, or 128 when the suffix is empty. The rollover begins with the exhausted allocation-search result, increments the native generation, and calls the allocator bitmap clear. Each loop step preserves the CPU and table addressing and sets its reservation bit with OR, retaining previously marked pairs. Scanning from the unsigned representation of −1 and using the actual strictly advancing iterator accounts for every possible CPU below the stable runtime limit. The two final stores establish the pending mask used by the switch. [Rollover proof](rollover.py)

The checker traces 32 ordinary scheduler cases over both supported ASID widths, either pending-mask word and both ordinary physical-PGD conversion arms. It reads the CPU number from the selected per-CPU area, checks the saved mm, resolves the atomic test-and-clear, and interprets the TTBR arguments with an arbitrary common page-aligned image relocation. The linked boot TCR calculation sets A1 and AS on every normal route through that write. `cpu_do_switch_mm` preserves the low 48 bits of TTBR1 and inserts the low 16 bits of the incoming numeric context before installing the selected physical PGD in TTBR0. The effective ASID depends on the CPU's implemented width. A 332-node control-flow check shows that when the lockless bypass is unavailable and the pending test returns true, every ordinary path reaching either final installation call passes the same ordered invalidate sequence. Numerical allocation semantics are checked for a current-generation context and a fresh context whose first candidate is available. [Control-flow and boot-register checks](bounds.py)

## When this protects a prior worker translation

- The guest must run these kernel bytes and the observed ordinary code alternatives. Runtime CPU numbering, per-CPU offsets, task/mm identities and allocation storage must be valid and separated. Hardware uses the established translation settings, implemented ASID width and appropriate VMID. The ordinary numeric traces take an available allocator lock and the capability branch without an indirect mitigation callback.
- Rollover, mask publication and the selected CPU’s subsequent activation must be serialized as described. The CPU cannot consume its pending bit or repopulate its active token through an unmodeled path between these events. The possible-CPU mask, `nr_cpu_ids` and CPU offsets must remain stable. The allocator generation must not wrap. The proof neither observes a particular deployment rollover nor proves progress to an eligible switch.
- To apply the pair-reservation result to a worker, its old hardware ASID must be represented by the captured active or fallback context, and that reservation must remain marked when the new slot is allocated. With architectural ASID matching, a distinct effective tag excludes the old **non-global** translation. Tag separation alone provides no such conclusion for global mappings.
- The local VMALLE1 route establishes an instruction executed on that CPU. Other CPUs have their own activation and pending-bit obligations. Other VMIDs, independent virtual or physical aliases, remapping, conflicting writes, safe page reuse and physical zeroing require separate evidence. No value of a worker byte is inspected, and no kernel operation is run.

## Reproduce

Use the published guest Image identified in the predecessor, Python 3.12, Capstone 5.0.6 and triton-library 1.0.0rc4. The two native backends are Z3 and Bitwuzla.

```sh
python -B proof/guest-worker-context-switch/check.py --kernel "$GUEST_IMAGE" --out /tmp/guest-worker-context-switch.json
cmp /tmp/guest-worker-context-switch.json proof/guest-worker-context-switch/evidence.json
```

A sparse worktree can supply the fully pinned predecessors with `--source-root`. Six altered instructions test active-token retirement, high-mask coverage, conditional bit clearing, local invalidation, tag installation and new-pair allocation. An additional control uses the original fast path to disprove an unconditional switch-flush claim. [Checker](check.py)
