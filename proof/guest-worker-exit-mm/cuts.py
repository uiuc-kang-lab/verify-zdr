"""Register and operand contracts at the actual syscall, detach and unmap boundaries."""

from image import require


def dispatch(image):
    image.block(
        0x3380,
        """
        msr sp_el0, x28
        mrs x25, esr_el1
        lsr x24, x25, #0x1a
        cmp x24, #0x15
        b.eq #0x3a80""",
    )
    image.block(
        image.symbol("el0_svc"),
        """
        adrp x27, #0x731000
        mov w26, w8
        mov w25, #0x124
        stp x0, x26, [sp, #0x110]
        msr daifclr, #0xa
        ldr x16, [x28]
        tst x16, #0xf80
        b.ne #0x3ad0
        cmp w26, w25
        b.hs #0x3ac4
        sub x19, x26, x25
        bic x19, x19, x26
        and x26, x26, x19, asr #63
        csdb
        ldr x16, [x27, x26, lsl #3]
        blr x16""",
    )
    number, limit = 94, 0x124
    mask = (1 << 64) - 1
    masked_index = number & (-((((number - limit) & mask) & (~number & mask)) >> 63))
    require(number < limit and masked_index == number, "wrong bounded syscall index")
    target = image.u64(0x731000 + 8 * masked_index)
    require(
        target - image.base
        == image.symbol("sys_exit_group")
        == image.symbol("SyS_exit_group"),
        "wrong syscall table target",
    )
    image.block(
        target - image.base,
        """
        stp x29, x30, [sp, #-0x10]!
        ubfiz w0, w0, #8, #8
        mov x29, sp
        call do_group_exit""",
    )
    image.block(
        image.symbol("do_group_exit"),
        """
        stp x29, x30, [sp, #-0x30]!
        mrs x1, sp_el0
        mov x29, sp
        stp x19, x20, [sp, #0x10]
        mov w19, w0
        ldr x20, [x1, #0x668]
        str x21, [x29, #0x20]
        tbnz w19, #7, #0x28b48
        ldr w0, [x20, #0x6c]
        tbz w0, #2, #0x28ae4
        ldr w19, [x20, #0x58]
        sxtw x0, w19
        call do_exit
        ldr x2, [x20, #0x60]
        cbnz x2, #0x28ad8
        ldr x0, [x1, #0x520]
        add x3, x1, #0x520
        cmp x3, x0
        b.eq #0x28adc""",
    )
    return {
        "syscall_number": number,
        "unsigned_limit": limit,
        "table_image_offset": "0x731000",
        "ordinary_flags_mask": "0xf80",
        "target": hex(target - image.base),
        "status_at_do_exit_on_sole_thread_no_prior_group_exit": 0,
    }


def detach(image):
    count = image.domination(
        image.symbol("do_exit"),
        image.symbol("complete_and_exit"),
        [0x283A8, 0x28704],
        [0x281FC, 0x28204, 0x28210],
    )
    nonnull = image.domination(
        image.symbol("do_exit"),
        image.symbol("complete_and_exit"),
        [0x283A8, 0x28704],
        [0x28358, 0x2837C],
        forced={0x28214: 0x28218},
    )
    image.block(
        0x281FC,
        """
        mrs x20, sp_el0
        call taskstats_exit
        ldr x21, [x20, #0x3c0]
        mov x0, x20
        mov x1, x21
        call exit_mm_release
        cbz x21, #0x28390
        mov x0, x21
        add x25, x21, #0x68
        call sync_mm_rss
        mov x0, x25
        call down_read
        ldr x23, [x21, #0x300]
        cbz x23, #0x28304""",
    )
    image.block(
        0x28304,
        """
        add x2, x21, #0x4c
        prfm pstl1strm, [x2]
        ldxr w0, [x2]
        add w0, w0, #1
        stxr w1, w0, [x2]
        cbnz w1, #0x2830c
        mrs x2, sp_el0
        ldr x0, [x2, #0x3c8]
        cmp x21, x0
        b.ne #0x2899c
        mov x3, #0
        add x0, x2, #0x6f8
        mov w4, #1
        prfm pstl1strm, [x0]
        ldaxr w1, [x0]
        eor w5, w1, w3
        cbnz w5, #0x28350
        stxr w5, w4, [x0]
        cbnz w5, #0x2833c
        cbnz w1, #0x289a0
        mrs x20, sp_el0
        str xzr, [x20, #0x3c0]
        mov x0, x25
        call up_read
        mov w0, #0
        add x1, x20, #0x6f8
        stlrb w0, [x1]
        mov x0, x21
        call mm_update_next_owner
        mov x0, x21
        call mmput""",
    )
    image.block(0x2899C, "brk #0x800\ncall queued_spin_lock_slowpath\nb #0x28354")
    for site in (0x283A8, 0x28704):
        image.block(site, "call exit_files")
    image.block(
        image.symbol("exit_mm_release"),
        """
        stp x29, x30, [sp, #-0x20]!
        mov x29, sp
        stp x19, x20, [sp, #0x10]
        mov x19, x0
        mov x20, x1
        call futex_exit_release
        mov x1, x20
        mov x0, x19
        call mm_release
        ldp x19, x20, [sp, #0x10]
        ldp x29, x30, [sp], #0x20
        ret""",
    )
    return {
        "current_task_mm_offset": 0x3C0,
        "active_mm_offset": 0x3C8,
        "mm_count_offset": 0x4C,
        "clear_store": "0x28358",
        "mmput_call": "0x2837c",
        "exit_files_sites": ["0x283a8", "0x28704"],
        "overapproximated_do_exit_cfg_nodes": count,
        "nonnull_cfg_nodes": nonnull,
        "nonnull_dominators_of_file_release": ["0x28358", "0x2837c"],
    }
