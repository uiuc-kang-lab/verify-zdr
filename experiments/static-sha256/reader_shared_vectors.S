.text
.global _start
_start:
    sub sp, sp, #2, lsl #12
    mov x0, #0
    add x1, sp, #1536
    mov x2, #152
    mov x8, #63
    svc #0
    cmp x0, #152
    b.ne fail
    add x0, sp, #896
    add x1, sp, #512
    add x2, sp, #1568
    add x3, sp, #1536
    add x4, sp, #1632
    ldr x5, [sp, #1680]
    add x10, sp, #1024
    str x10, [x1, #16]
    movz x11, #0xe3e8
    movk x11, #0xba, lsl #16
    str x11, [x1, #24]
    add x11, sp, #1152
    str x11, [x1, #32]
    add x11, sp, #1728
    str x11, [x1, #40]
    movz x12, #0xe4f8
    movk x12, #0xba, lsl #16
    str x12, [x1, #48]
    movi v0.16b, #0xcf
    stp q0, q0, [x11]
    movi v0.16b, #0xa5
    stp q0, q0, [x0]
    strb w12, [x0, #32]
    movi v0.16b, #0xda
    stp q0, q0, [x10]
    stp q0, q0, [x10, #32]
    bl read_handshake
    add x1, sp, #896
    mov x2, #33
    bl write_result
    add x1, sp, #1568
    mov x2, #64
    bl write_result
    add x1, sp, #1728
    mov x2, #32
    bl write_result
    add x1, sp, #1024
    mov x2, #64
    bl write_result
    mov x0, #0
    b exit
write_result:
    mov x0, #1
    mov x8, #64
    svc #0
    ret
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
