/* Exercise the pinned Primitives::open using its real RELRO Cipher vtable.
   Input is key[32], nonce u64 LE, handshake hash[32], and detached tag[16].
   The two bytes surrounding the destination witness its zero-length frame. */
.text
.global _start
_start:
    sub sp, sp, #512
    mov x28, sp
again:
    add x9, x28, #64
    mov x10, #88
read_more:
    mov x0, #0
    mov x1, x9
    mov x2, x10
    mov x8, #63
    svc #0
    cbz x0, eof
    tbnz x0, #63, fail
    add x9, x9, x0
    subs x10, x10, x0
    b.ne read_more
    add x11, x28, #176
    mov x12, #0x0d50
    movk x12, #0x5f, lsl #16
    stp x11, x12, [x28, #272]
    mov x11, #-1
    stp x11, x11, [x28, #176]
    stp x11, x11, [x28, #192]
    mov w11, #0xc5a3
    strh w11, [x28, #210]
    str xzr, [sp]
    add x0, x28, #224
    add x1, x28, #64
    ldr x2, [x28, #96]
    add x3, x28, #104
    mov x4, #32
    add x5, x28, #136
    mov x6, #16
    add x7, x28, #211
    bl client_open
    str x1, [x28, #164]
    strb w0, [x28, #175]
    ldrh w9, [x28, #210]
    sturh w9, [x28, #208]
    ldur x12, [x28, #164]
    stur x12, [x28, #167]
    add x9, x28, #167
    mov x10, #43
write_more:
    mov x0, #1
    mov x1, x9
    mov x2, x10
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le fail
    add x9, x9, x0
    subs x10, x10, x0
    b.ne write_more
    b again
eof:
    cmp x10, #88
    b.ne fail
    mov x0, #0
    b exit
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
