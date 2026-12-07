// Standalone AArch64 Linux probe. Input is 3 vectors and a scalar,
// 56 bytes total. Return each complete architectural result to the caller.
.global _start
.text
_start:
    sub     sp, sp, #96
    mov     x0, #0
    mov     x1, sp
    mov     x2, #56
    mov     x8, #63
    svc     #0
    cmp     x0, #56
    b.ne    .Lfail

    ldr     q0, [sp]
    ldp     q5, q4, [sp, #16]
    ldr     x7, [sp, #48]
    bsl     v0.16b, v5.16b, v4.16b
    str     q0, [sp]

    movi    v0.16b, #255
    fmov    s0, w7
    str     q0, [sp, #16]

    cmeq    v2.16b, v5.16b, #0
    addp    v3.16b, v5.16b, v4.16b
    mov     x9, #-1
    umov    w9, v5.h[7]
    stp     q2, q3, [sp, #32]
    str     x9, [sp, #64]

    adr     x30, .Lcallee
    blr     x30
.Lafter_call:
    mov     x0, #1
    mov     x1, sp
    mov     x2, #72
    mov     x8, #64
    svc     #0
    cmp     x0, #72
    b.ne    .Lfail
    mov     x0, #0
    b       .Lexit
.Lcallee:
    adr     x10, .Lafter_call
    cmp     x30, x10
    b.ne    .Lfail
    ret
.Lfail:
    mov     x0, #1
.Lexit:
    mov     x8, #93
    svc     #0
