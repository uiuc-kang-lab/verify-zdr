.text
.global _start
_start:
    sub sp, sp, #7, lsl #12
    mov x19, sp
    mov x20, #24580
.Lread:
    mov x0, #0
    mov x1, x19
    mov x2, x20
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le .Lfail
    add x19, x19, x0
    subs x20, x20, x0
    b.ne .Lread
    ldr w9, [sp]
    msr fpcr, x9
    isb
    add x0, sp, #4
    mov x1, #3072
    add x2, x0, #3, lsl #12
    mov x3, #3072
    bl silu_mul
    add x19, sp, #4
    mov x20, #24576
.Lwrite:
    mov x0, #1
    mov x1, x19
    mov x2, x20
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le .Lfail
    add x19, x19, x0
    subs x20, x20, x0
    b.ne .Lwrite
    mov x0, #0
    b .Lexit
.Lfail:
    mov x0, #1
.Lexit:
    mov x8, #93
    svc #0
