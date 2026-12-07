.text
.global _start
_start:
    sub sp, sp, #96
    // Input is the {file descriptor, slice offset, slice size} triple.
    mov x0, #0
    mov x1, sp
    mov x2, #24
    mov x8, #63
    svc #0
    cmp x0, #24
    b.ne .Lfail
    ldp x4, x20, [sp]
    ldr x21, [sp, #16]
    adds x1, x20, x21
    b.cs .Lfail
    // Supply a valid address for an empty slice without mapping a zero length.
    add x19, sp, #64
    cbz x1, .Lhash
    mov x0, #0
    mov x2, #1
    mov x3, #2
    mov x5, #0
    mov x8, #222
    svc #0
    cmn x0, #4095
    b.cs .Lfail
    add x19, x0, x20
.Lhash:
    mov x9, #0x5a5a
    str x9, [sp, #24]
    str x9, [sp, #64]
    add x0, sp, #32
    mov x1, x19
    mov x2, x21
    bl owned_digest
    ldr x10, [sp, #24]
    ldr x11, [sp, #64]
    mov x9, #0x5a5a
    cmp x10, x9
    ccmp x11, x9, #0, eq
    b.ne .Lfail
    mov x0, #1
    add x1, sp, #32
    mov x2, #32
    mov x8, #64
    svc #0
    cmp x0, #32
    b.ne .Lfail
    mov x0, #0
    b .Lexit
.Lfail:
    mov x0, #1
.Lexit:
    mov x8, #93
    svc #0
