.text
.global _start
_start:
    sub sp, sp, #5, lsl #12
    mov x0, #0
    add x1, sp, #8
    mov x2, #4
    mov x8, #63
    svc #0
    cmp x0, #4
    b.ne .Lfailed
    ldr w9, [sp, #8]
    msr fpcr, x9
    isb
    mov x4, #2048
    str x4, [sp]
    add x0, sp, #16
    mov x1, #27
    mov x2, #0
    mov x8, #28
    mov x9, #1
    stp x8, x9, [x0]
    adr x10, .Lcache
    stp x4, x10, [x0, #32]
    mov x11, #57344
    stp x11, x11, [x0, #48]
    strb w9, [x0, #64]
    adr x3, .Lquery
    add x5, sp, #112
    mov x6, #2048
    add x7, x5, #2, lsl #12
    mov x22, x7
    mov x9, #0x91ac
    stur x9, [x7, #-8]
    add x10, x7, #2, lsl #12
    str x9, [x10]
    bl attention
    cmp w0, #255
    b.ne .Lfailed
    sub x1, x22, #8
    mov x0, #1
    mov x2, #8208
    mov x8, #64
    svc #0
    cmp x0, x2
    b.ne .Lfailed
    mov x0, #0
    b .Lexit
.Lfailed:
    mov x0, #1
.Lexit:
    mov x8, #93
    svc #0

.balign 16
.Lquery:
    .incbin "query"
.Lcache:
    .zero 27*8192
    .incbin "record"
