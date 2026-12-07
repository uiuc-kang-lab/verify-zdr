.text
.global _start
_start:
    sub sp, sp, #2, lsl #12
    mov x0, #0
    add x1, sp, #2048
    mov x2, #97
    mov x8, #63
    svc #0
    cmp x0, #97
    b.ne fail
    add x0, sp, #8
    add x1, sp, #128
    add x2, sp, #224
    add x3, sp, #352
    str x1, [x0, #16]
    movz x9, #0xe3e8
    movk x9, #0xba, lsl #16
    str x9, [x0, #24]
    str x2, [x0, #32]
    str x3, [x0, #40]
    movz x9, #0xe4f8
    movk x9, #0xba, lsl #16
    str x9, [x0, #48]
    ldrb w9, [sp, #2144]
    str xzr, [x0]
    cbz w9, absent
    str x1, [x0]
absent:
    mov x0, sp
    add x1, sp, #2048
    add x2, sp, #2080
    add x3, sp, #2112
    add x8, sp, #768
    bl build_responder
    add x1, sp, #768
    mov x2, #401
    bl emit
    add x1, sp, #2048
    mov x2, #32
    bl emit
    add x1, sp, #8
    mov x2, #8
    bl emit
    mov x0, #0
    b exit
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
