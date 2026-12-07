// Runs after the linked musl startup. Provide the live worker objects used by
// this cutpoint. FD 1 is an already connected socket; its creation is external.
run_case:
    sub sp, sp, #8, lsl #12
    add sp, sp, #1, lsl #12
    add x29, sp, #0x820
    add x9, sp, #0xa00
    str x9, [sp,#0x40]
    mov w10, #-1
    str w10, [x9]
    strb wzr, [x9,#4]
    add x9, sp, #0xa10
    mov w10, #1
    str w10, [x9]
    str x9, [sp,#0x138]
    add x9, sp, #1, lsl #12
    str x9, [sp,#0x28]
    str xzr, [sp,#0x38]
    ldr x9, =0xb05984
    br x9
