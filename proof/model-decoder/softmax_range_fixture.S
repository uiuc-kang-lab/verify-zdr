/* Input: mode (0=softmax, 1=numerator at the scalar exponential cut),
 * count, FPCR, then count raw scores. The test driver stops at a linked PC. */
.text
.global _start
_start:
    sub sp, sp, #3, lsl #12
    mov x0, #0
    add x1, sp, #96
    mov x2, #12
    mov x8, #63
    svc #0
    cmp x0, #12
    b.ne .Lfailed
    ldp w19, w16, [sp, #96]
    ldr w8, [sp, #104]
    msr fpcr, x8
    isb
    cbz x16, .Lfailed
    cmp x16, #2048
    b.hi .Lfailed
    add x5, sp, #128
    mov x0, #0
    mov x1, x5
    lsl x2, x16, #2
    mov x8, #63
    svc #0
    cmp x0, x2
    b.ne .Lfailed
    mov w8, #0x62f5
    movk w8, #0xa38c, lsl #16
    stur w8, [x5, #-4]
    str w8, [x5, x16, lsl #2]
    and x8, x16, #-8
    stp x8, x16, [sp, #16]
    sub x2, x16, #1
    adr x8, .Lconstants
    ldp w9, w10, [x8], #8
    stp w9, w10, [sp, #48]
    ldp s8, s9, [x8], #8
    ldp s10, s11, [x8], #8
    ldp s12, s13, [x8], #8
    ldp s14, s15, [x8]
    cbnz w19, .Lexp
    ldr x8, =0xb3b07c
    br x8
.Lexp:
    /* State immediately after subtracting the maximum on the final trip. */
    mov x8, x5
    mov x9, #1
    mov w13, #0x7f800000
    fmov s0, wzr
    ldr s2, [x5]
    ldr x10, =0xb3b0d4
    br x10
.Lfailed:
    mov x0, #1
    mov x8, #93
    svc #0
.balign 4
.Lconstants:
    .word 0xbf317200, 0x3fb8aa3b, 0xc2cff1b5, 0x42b17218
    .word 0x3d2aaaab, 0x3e2aaaab, 0xb5bfbe8e, 0x3c088889, 0x39500d01, 0x3ab60b61
