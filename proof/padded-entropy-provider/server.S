// Input byte is whether this fixture handle was already poisoned; second byte is fill size.
.text
.global _start
_start:
    sub sp, sp, #512
    mov x0, #0
    mov x1, sp
    mov x2, #2
    mov x8, #63
    svc #0
    cmp x0, #2
    b.ne failed
    ldrb w9, [sp]
    ldrb w2, [sp, #1]
    cmp w2, #32
    b.hi failed
    add x0, sp, #16
    mov w10, #-1
    str w10, [x0]
    strb w9, [x0,#4]
    add x1, sp, #33
    movi v0.16b, #201
    stp q0, q0, [x1]
    bl nsm
    strb w0, [sp,#31]
    ldrb w0, [sp,#20]
    strb w0, [sp,#32]
    mov x0, #1
    add x1, sp,#31
    mov x2,#34
    mov x8,#64
    svc #0
    cmp x0,#34
    b.ne failed
    mov x0,#0
    b exit
failed:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
