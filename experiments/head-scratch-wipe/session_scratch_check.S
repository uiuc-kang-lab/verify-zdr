    /* Verify only the proved zero ranges and two public attention constants.
       x24 == 0 is the completed public-checkpoint inference. Later requests
       can return early without reaching a normally successful decoder step. */
    cbnz x24, cleared_scratch_done
    sub x9, sp, #1216
    mov x10, #42
    mov x11, x9
cleared_scratch_first:
    ldr x12, [x11], #8
    cbnz x12, failed
    subs x10, x10, #1
    b.ne cleared_scratch_first
    ldr x12, [x9, #456]
    cbnz x12, failed
    ldr w12, [x9, #376]
    mov w11, #0x7200
    movk w11, #0xbf31, lsl #16
    cmp w12, w11
    b.ne failed
    ldr w12, [x9, #380]
    mov w11, #0xaa3b
    movk w11, #0x3fb8, lsl #16
    cmp w12, w11
    b.ne failed
cleared_scratch_done:
