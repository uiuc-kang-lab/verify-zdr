.text
.global _start
_start:
    sub sp, sp, #128
    mov x0, #0
    add x1, sp, #96
    mov x2, #8
    mov x8, #63
    svc #0
    cmp x0, #8
    b.ne .Lfailed
    ldp w10, w11, [sp, #96]
    msr fpcr, x11
    isb
    mov x2, xzr
    mov x16, #1
    stp xzr, x16, [sp, #16]
    add x5, sp, #80
    mov w9, #0xac5e
    movk w9, #0x3b7c, lsl #16
    stur w9, [x5, #-4]
    stp w10, w9, [x5]
    adr x8, .Lconstants
    ldp w9, w10, [x8], #8
    stp w9, w10, [sp, #48]
    ldp s8, s9, [x8], #8
    ldp s10, s11, [x8], #8
    ldp s12, s13, [x8], #8
    ldp s14, s15, [x8]
    ldr x8, =0xb3b07c
    br x8
.Lfailed:
    mov x0, #1
    mov x8, #93
    svc #0
.balign 4
.Lconstants:
    .word 0xbf317200, 0x3fb8aa3b, 0xc2cff1b5, 0x42b17218
    .word 0x3d2aaaab, 0x3e2aaaab, 0xb5bfbe8e, 0x3c088889, 0x39500d01, 0x3ab60b61
