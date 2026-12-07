.text
.global _start
_start:
    sub sp, sp, #1, lsl #12
    mov x0, #0
    mov x1, sp
    mov x2, #2048
    mov x8, #63
    svc #0
    cmp x0, #224
    b.lt fail
    ldp w9, w10, [sp]
    sub x11, x0, #224
    cmp x11, x10
    b.ne fail
    ldr x11, =0x609528
    str w9, [x11]
    add x19, sp, #8
    mov x0, x19
    add x1, x19, #216
    mov x2, x10
    bl sha384_update
    cmp x0, #1
    b.ne fail
    // Return the complete native SHA512_CTX for field-wise comparison.
    mov x0, #1
    add x1, sp, #8
    mov x2, #216
    mov x8, #64
    svc #0
    cmp x0, #216
    b.ne fail
    mov x0, #0
    b exit
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
