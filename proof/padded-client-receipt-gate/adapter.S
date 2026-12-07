// Exercise the pinned client hash and TCP frame writer against a local socket.
// The 61,470-byte test ciphertext body, or a smaller one, follows a local header.
.text
.global _start
_start:
    sub sp, sp, #17, lsl #12
    add x9, sp, #1024
    msr tpidr_el0, x9
    mov x19, sp
    mov x20, #8
    bl read_all
    ldp w21, w22, [sp]
    add x19, sp, #2048
    mov x20, x22
    bl read_all
    cmp w21, #2
    b.eq decode
    add x0, sp, #2048
    mov x1, x22
    add x8, sp, #32
    bl hash
    // Zero denotes the inherited socket; -1 is the deliberate EBADF case.
    str w21, [sp, #80]
    add x9, sp, #80
    str x9, [sp, #88]
    add x0, sp, #88
    add x1, sp, #32
    mov x2, #32
    mov x3, #32
    bl writer
    str w0, [sp, #28]
    mov x0, #1
    add x1, sp, #28
    mov x2, #36
    mov x8, #64
    svc #0
    cmp x0, #36
    b.ne failed
    mov x0, #0
    b exit
decode:
    // Kind::Response with the actual eight zero request-ID bytes of the caller.
    mov w9, #1
    strb w9, [sp, #96]
    str xzr, [sp, #97]
    stp xzr, xzr, [sp, #144]
    add x0, sp, #96
    mov w1, #6
    add x2, sp, #2048
    mov x3, x22
    add x4, sp, #144
    mov x5, #16
    bl unpack
    cbnz x0, have_length
    mov x1, xzr  // The length register is unspecified on None.
have_length:
    stp w0, w1, [sp, #136]
    mov x0, #1
    add x1, sp, #136
    mov x2, #24
    mov x8, #64
    svc #0
    cmp x0, #24
    b.ne failed
    mov x0, #0
    b exit
read_all:
    mov x0, #0
    mov x1, x19
    mov x2, x20
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le failed
    add x19, x19, x0
    subs x20, x20, x0
    b.ne read_all
    ret
failed:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
