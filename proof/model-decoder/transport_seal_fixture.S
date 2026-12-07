/* Ordinary service Snow seal entry with separately aligned input/output and
   independently checked guard bytes across the whole output allocation. */
.text
.global _start
_start:
    sub sp, sp, #0x21, lsl #12
    mov x19, sp
    mov x1, x19
    mov x2, #8
    bl read_all
    ldr x28, [x19]
again:
    cbz x28, done
    mov x1, x19
    mov x2, #64
    bl read_all
    ldp x20, x21, [x19,#32]   /* length and source alignment */
    ldp x22, x23, [x19,#48]   /* destination alignment and nonce */
    mov w9, #61450
    cmp x20, x9
    b.hi fail
    cmp x21, #15
    b.hi fail
    cmp x22, #15
    b.hi fail
    add x24, x19, #256
    add x24, x24, x21
    mov x1, x24
    mov x2, x20
    bl read_all
    add x26, x19, #0x11, lsl #12
    add x25, x26, #16
    add x25, x25, x22
    mov x9, x26
    mov w10, #61530
    mov w11, #0xa7
paint:
    strb w11, [x9], #1
    subs x10, x10, #1
    b.ne paint
    mov x0, x19
    mov x1, x23
    mov x2, x19
    mov x3, xzr
    mov x4, x24
    mov x5, x20
    mov x6, x25
    mov w7, #61466
    bl aead_noise_encrypt
    add x27, x20, #16
    cmp x0, x27
    b.ne fail
    mov x9, x26
    mov x10, x25
    bl guard
    add x9, x25, x27
    mov w10, #61530
    add x10, x26, x10
    bl guard
    mov x1, x19
    mov x2, #64
    bl write_all
    mov x1, x24
    mov x2, x20
    bl write_all
    mov x1, x25
    mov x2, x27
    bl write_all
    sub x28, x28, #1
    b again
guard:
    cmp x9, x10
    b.eq finished
    ldrb w11, [x9], #1
    cmp w11, #0xa7
    b.ne fail
    b guard
read_all:
    mov w8, #63
    mov x0, xzr
    b io
write_all:
    mov w8, #64
    mov w0, #1
io:
    svc #0
    cmp x0, #0
    b.le fail
    add x1, x1, x0
    subs x2, x2, x0
    b.eq finished
    cmp w8, #63
    b.eq read_all
    b write_all
finished:
    ret
done:
    mov x0, xzr
    b exit
fail:
    mov w0, #1
exit:
    mov w8, #93
    svc #0
