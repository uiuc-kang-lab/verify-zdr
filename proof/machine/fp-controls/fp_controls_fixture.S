.text
.global _start
_start:
    sub sp, sp, #64
    mov x0, #0
    mov x1, sp
    mov x2, #16
    mov x8, #63
    svc #0
    cmp x0, #16
    b.ne .Lfailed
    ldp x9, x10, [sp]
    msr fpcr, x9
    msr fpsr, x10
    isb
    mrs x9, fpcr
    mrs x10, fpsr
    stp x9, x10, [sp]
    bl fp_valid
    str x0, [sp, #16]
    bl fp_establish
    str x0, [sp, #24]
    mrs x9, fpcr
    mrs x10, fpsr
    stp x9, x10, [sp, #32]
    bl fp_valid
    str x0, [sp, #48]
    mov x0, #1
    mov x1, sp
    mov x2, #56
    mov x8, #64
    svc #0
    cmp x0, #56
    b.ne .Lfailed
    mov x0, #0
    b .Lexit
.Lfailed:
    mov x0, #1
.Lexit:
    mov x8, #93
    svc #0
