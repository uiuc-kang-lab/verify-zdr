.text
.global _start
_start:
    sub sp, sp, #2, lsl #12
    mov x26, sp
    mov x0, #0
    mov x1, x26
    mov x2, #96
    mov x8, #63
    svc #0
    cmp x0, #96
    b.ne fail

    add x19, x26, #512                 // Ready Handshake
    eor v0.16b, v0.16b, v0.16b
    str xzr, [x19, #408]
    add x11, x26, #2048
    adr x9, fill_random
    str x9, [x11, #24]
    stp x26, x11, [x19]                // deterministic entropy callback
    add x10, x26, #2112
    ldr x11, =0x5f0c20
    stp x10, x11, [x19, #16]
    add x10, x26, #2240
    ldr x11, =0x5f0ca0
    stp x10, x11, [x19, #32]
    add x10, x26, #2432
    ldr x11, =0x5f0d50
    stp x10, x11, [x19, #48]
    ldr x10, [x26]
    mov x11, #2
    bfi x10, x11, #24, #8
    str x10, [x19, #336]
    ldp q0, q1, [x26, #32]
    add x9, x19, #344
    stp q0, q1, [x9]
    ldp q0, q1, [x26, #64]
    stp q0, q1, [x9, #32]
    add x0, x26, #1280                 // Option<Handshake> storage
    mov x1, x19
    add x2, x26, #2688                 // caller's 48-byte record buffer
    bl client_initiate
    add x25, x26, #1280
    add x1, x26, #2688
    mov x2, #48
    bl emit
    add x1, x25, #64
    mov x2, #208                      // CK, hash, seed, peer, binding, saved record
    bl emit
    add x1, x25, #339
    mov x2, #1
    bl emit
    mov x0, #0
    b exit
fill_random:
    cmp x2, #32
    b.ne fail
    ldp q0, q1, [x0]
    stp q0, q1, [x1]
    mov w0, #255
    ret
emit:
    mov x0, #1
    mov x8, #64
    svc #0
    ret
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
