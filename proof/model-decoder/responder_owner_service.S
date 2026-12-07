.text
.global _start
_start:
    sub sp, sp, #3, lsl #12
    mov x26, sp
    mov x0, #0
    add x1, x26, #2048
    mov x2, #176                    // static, public, binding, ephemeral, first
    mov x8, #63
    svc #0
    cmp x0, #176
    b.ne fail
    add x9, x26, #2144
    add x10, x26, #480
    adr x11, fill_random
    str x11, [x10, #24]
    stp x9, x10, [x26, #8]        // RNG receiver and fixture vtable
    add x9, x26, #128
    ldr x10, =0xbae3e8
    stp x9, x10, [x26, #24]
    add x9, x26, #224
    str x9, [x26, #40]
    add x9, x26, #352
    ldr x10, =0xbae4f8
    stp x9, x10, [x26, #48]
    add x19, x26, #768             // Started with no owned evidence allocation
    str xzr, [x19]
    mov x0, x26
    add x1, x26, #2048
    add x2, x26, #2080
    add x3, x26, #2112
    add x8, x19, #24
    bl build_responder
    ldrb w9, [x19, #424]
    cmp w9, #1
    b.ne fail
    mov x0, x19
    add x1, x26, #2176
    mov x2, #48
    add x3, x26, #1504
    add x8, x26, #1568
    bl finish
    add x9, x26, #1568
    add x1, x9, #283
    mov x2, #1
    bl emit
    add x1, x26, #1504
    mov x2, #48
    bl emit
    add x1, x26, #1568
    mov x2, #64
    bl emit
    mov x0, #0
    b exit
fill_random:
    cmp x2, #32
    b.ne fail
    ldp q0, q1, [x0]
    stp q0, q1, [x1]
    mov w0, #255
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
