.text
.global _start
_start:
    sub sp, sp, #2, lsl #12
    add x26, sp, #1, lsl #12
    mov x0, #0
    mov x1, x26
    mov x2, #96
    mov x8, #63
    svc #0
    cmp x0, #96
    b.ne fail

    // Enter the original function with a ready initiator owning the traits.
    add x19, x26, #512
    add x23, sp, #2048
    add x11, x26, #1792
    adr x9, fill_random
    str x9, [x11, #24]
    stp x26, x11, [x19]
    add x11, x26, #1920
    adr x9, report_state
    str x9, [x11, #48]
    add x10, x23, #448
    stp x10, x11, [x19, #16]
    add x10, x26, #1024
    movz x11, #0x0ca0
    movk x11, #0x5f, lsl #16
    stp x10, x11, [x19, #32]

    // Vary the unrelated bits of the enum word alongside the actual seeds.
    ldr x10, [x26]
    mov x11, #2
    bfi x10, x11, #24, #8
    str x10, [x19, #336]
    ldp q0, q1, [x26, #32]
    add x9, x19, #344
    stp q0, q1, [x9]
    ldp q0, q1, [x26, #64]
    stp q0, q1, [x9, #32]
    add x0, x26, #2304
    mov x1, x19
    add x2, x26, #2816
    add sp, x23, #992
    b client_initiate
fill_random:
    cmp x2, #32
    b.ne fail
    ldp q0, q1, [x0]
    stp q0, q1, [x1]
    mov w0, #255
    ret
report_state:
    // The writer reaches its first DH setter after installing CK and H.
    mov x19, x0
    mov x1, x19
    mov x2, #64
    bl emit
    sub x1, x19, #32
    mov x2, #32
    bl emit
    add x1, x19, #432
    mov x2, #32
    bl emit
    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #1
    mov x8, #93
    svc #0
emit:
    mov x0, #1
    mov x8, #64
    svc #0
    ret
