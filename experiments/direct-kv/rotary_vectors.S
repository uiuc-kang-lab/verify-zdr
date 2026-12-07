/* Initialize finite public projections and enter the decoder's true position setup. */
.text
.global _start
_start:
    sub sp, sp, #18, lsl #12
    mov x19, sp
    sub sp, sp, #912
    mov x0, #0
    add x1, sp, #312
    mov x2, #32
    mov x8, #63
    svc #0
    cmp x0, #32
    b.ne fail
    ldr x1, [sp, #320]
    str x1, [sp, #152]
    str xzr, [sp, #184]
    mov x1, #2
    str x1, [sp, #200]
    adr x10, projections
    mov x11, #8296
    add x11, x19, x11
    mov x12, #1024
copy:
    ldr q0, [x10], #16
    str q0, [x11], #16
    subs x12, x12, #1
    b.ne copy
    add x20, sp, #288
    mov x22, x20
    add x21, x19, #4, lsl #12
    adr x23, scales
    mov w10, #0x800
    movk w10, #0xc0, lsl #16
    sub x23, x23, x10
    b model_step + 0xec
fail:
    mov x0, #1
    mov x8, #93
    svc #0
.balign 16
projections:
    .incbin "projections.bin"
scales:
    .incbin "scales.bin"
