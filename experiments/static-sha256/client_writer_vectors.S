.text
.global _start
_start:
    sub sp, sp, #2, lsl #12
    mov x0, #0
    add x1, sp, #1024
    mov x2, #128
    mov x8, #63
    svc #0
    cmp x0, #128
    b.ne failed

    // The client stores a data pointer and a method table for each trait.
    add x9, sp, #128
    ldr x10, =0x5f0c20
    stp x9, x10, [sp, #16]
    add x11, sp, #224
    ldr x10, =0x5f0ca0
    stp x11, x10, [sp, #32]
    add x12, sp, #384
    ldr x10, =0x5f0d50
    stp x12, x10, [sp, #48]
    movi v0.16b, #0xda
    stp q0, q0, [x9]
    stp q0, q0, [x9, #32]
    movi v0.16b, #0xcf
    stp q0, q0, [x12]
    movi v0.16b, #0xa5
    stp q0, q0, [sp, #480]
    str q0, [sp, #512]

    mov x0, sp
    add x1, sp, #1088
    add x2, sp, #1024
    add x3, sp, #1056
    add x4, sp, #480
    bl client_write_handshake
    strb w0, [sp, #528]
    add x1, sp, #528
    mov x2, #1
    bl emit
    add x1, sp, #480
    mov x2, #48
    bl emit
    add x1, sp, #1088
    mov x2, #64
    bl emit
    add x1, sp, #384
    mov x2, #32
    bl emit
    add x1, sp, #128
    mov x2, #64
    bl emit
    mov x0, #0
    b exit
emit:
    mov x0, #1
    mov x8, #64
    svc #0
    ret
failed:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
