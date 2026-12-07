"""Static binding of the actual caller and the qualified TLB completion cuts."""


def inspect(img):
    img.block(0x14409C, "call unmap_page_range")
    img.block(
        0x14D7C4,
        """
       call unmap_vmas
       mov x3, #0
       mov x2, #0
       mov x1, x19
       add x0, x29, #0x30
       call free_pgtables
       mov x2, #-1
       mov x1, #0
       add x0, x29, #0x30
       call tlb_finish_mmu""",
    )
    img.block(
        img.symbol("tlb_finish_mmu"),
        """
       stp x29, x30, [sp, #-0x20]!
       mov x29, sp
       str x19, [sp, #0x10]
       mov x19, x0
       ldr x3, [x0]
       ldr w3, [x3, #0x34c]
       cmp w3, #1
       cset w3, gt
       call arch_tlb_finish_mmu""",
    )
    img.block(
        img.symbol("arch_tlb_finish_mmu"),
        """
       stp x29, x30, [sp, #-0x20]!
       tst w3, #0xff
       mov x29, sp
       str x20, [sp, #0x18]
       mov x20, x0
       b.eq #0x142e18
       ldp x0, x3, [x0, #0x10]
       sub w2, w2, w1
       add x2, x2, x1
       cmp x0, x1
       csel x1, x0, x1, ls
       cmp x2, x3
       csel x2, x2, x3, hs
       stp x1, x2, [x20, #0x10]
       mov x0, x20
       call tlb_flush_mmu_tlbonly
       call tlb_flush_mmu_free""",
    )
    return {
        "pte_clear": "0x143c74",
        "gather_update": "0x143c94",
        "range_full_mm_exit_branch": "0x143b98",
        "finish_tlb_only_call": "0x142e1c",
        "full_mm_tlb_only_helper": "0x141a60",
    }
