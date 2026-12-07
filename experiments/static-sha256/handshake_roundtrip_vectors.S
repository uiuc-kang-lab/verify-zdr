.text
.global _start
_start:
    sub sp, sp, #2, lsl #12
    mov x0, #0
    add x1, sp, #2048
    mov x2, #161
    mov x8, #63
    svc #0
    cmp x0, #161
    b.ne fail
    mov x0, sp
    add x1, sp, #128
    add x2, sp, #224
    add x3, sp, #352
    bl init_adapter
    add x0, sp, #416
    add x1, sp, #496
    add x2, sp, #576
    add x3, sp, #720
    bl init_adapter
    add x9, sp, #2144
    ldp q0, q1, [x9]
    ldp q2, q3, [x9, #32]
    add x10, sp, #768
    stp q0, q1, [x10]
    stp q2, q3, [x10, #32]
    stp q0, q1, [x10, #64]
    stp q2, q3, [x10, #96]
    mov x0, sp
    add x1, sp, #768
    add x2, sp, #2048
    add x3, sp, #2112
    add x4, sp, #928
    bl write_handshake
    strb w0, [sp, #1040]
    add x1, sp, #928
    mov x2, #48
    bl emit
    ldrb w9, [sp, #2208]
    cmp w9, #1
    b.ne read_wire
    ldrb w10, [sp, #975]
    eor w10, w10, #128
    strb w10, [sp, #975]
read_wire:
    add x0, sp, #992
    add x1, sp, #416
    add x2, sp, #832
    add x3, sp, #2080
    add x4, sp, #928
    mov x5, #48
    bl read_handshake
    add x1, sp, #1040
    mov x2, #1
    bl emit
    add x1, sp, #992
    mov x2, #33
    bl emit
    add x1, sp, #768
    mov x2, #128
    bl emit
    add x1, sp, #352
    mov x2, #32
    bl emit
    add x1, sp, #720
    mov x2, #32
    bl emit
    add x1, sp, #128
    mov x2, #64
    bl emit
    add x1, sp, #496
    mov x2, #64
    bl emit
    mov x0, #0
    b exit
init_adapter:
    str x1, [x0, #16]
    movz x10, #0xe3e8
    movk x10, #0xba, lsl #16
    str x10, [x0, #24]
    str x2, [x0, #32]
    str x3, [x0, #40]
    movz x10, #0xe4f8
    movk x10, #0xba, lsl #16
    str x10, [x0, #48]
    movi v0.16b, #0xda
    stp q0, q0, [x1]
    stp q0, q0, [x1, #32]
    movi v0.16b, #0xcf
    stp q0, q0, [x3]
    ret
emit:
    mov x0, #1
    mov x8, #64
    svc #0
    ret
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
