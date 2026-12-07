.text
.global _start
_start:
    sub sp, sp, #2, lsl #12
    mov x0, #0
    add x1, sp, #2048
    mov x2, #96
    mov x8, #63
    svc #0
    cmp x0, #96
    b.ne fail
    add x9, sp, #2048
    add x10, sp, #449
    ldp q0, q1, [x9]
    stp q0, q1, [x10]
    add x19, sp, #1408
    add x10, x19, #344
    ldp q0, q1, [x9, #32]
    stp q0, q1, [x10]
    ldp q0, q1, [x9, #64]
    stp q0, q1, [x10, #32]
    // The first DH setter in the subsequent writer marks the observation point.
    add x9, sp, #448
    str x9, [sp, #368]
    add x9, sp, #2640
    str x9, [sp, #376]
    adr x10, report_state
    str x10, [x9, #48]
    add x9, sp, #2480
    str x9, [sp, #384]
    movz x9, #0x0ca0
    movk x9, #0x5f, lsl #16
    str x9, [sp, #392]
    add x21, sp, #208
    add x25, sp, #448
    add x29, sp, #912
    b client_initiate+284
fail:
    mov x0, #1
    mov x8, #93
    svc #0

report_state:
    // X0 is the callback receiver. Its base here is the completed CK/H pair.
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
emit:
    mov x0, #1
    mov x8, #64
    svc #0
    ret
