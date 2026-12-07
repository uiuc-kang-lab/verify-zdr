.text
.global _start
_start:
    sub sp, sp, #1, lsl #12
    mov x21, sp
    add x22, sp, #256
    add x23, sp, #320
    mov x0, #0
    mov x1, x23
    mov x2, #2048
    mov x8, #63
    svc #0
    cmp x0, #16
    b.lt fail
    ldr w10, [x23], #4
    sub x0, x0, #4
    cmp w10, #1
    b.eq block
    cmp w10, #2
    b.eq final_context
    cbnz w10, fail
    ldp w24, w25, [x23]
    ldr w26, [x23, #8]
    sub x9, x0, #12
    cmp x9, x24
    b.ne fail
    cmp x25, x24
    b.hi fail
    ldr x9, =0x609528
    str w26, [x9]
    add x23, x23, #12
    movi v0.16b, #0xa5
    mov x9, x21
    mov w10, #13
fill:
    str q0, [x9], #16
    subs w10, w10, #1
    b.ne fill
    str d0, [x9]
    mov x0, x21
    ldr x27, =0x5cc260
    mov x1, xzr
    ldr x9, [x27, #136]
    blr x9
    cmp x0, #1
    b.ne fail
    mov x0, x21
    mov x1, x23
    mov x2, x25
    ldr x9, [x27, #24]
    blr x9
    cmp x0, #1
    b.ne fail
    mov x0, x21
    add x1, x23, x25
    sub x2, x24, x25
    ldr x9, [x27, #24]
    blr x9
    cmp x0, #1
    b.ne fail
    mov x0, x21
    mov x1, x22
    add x2, sp, #304
    mov x3, #48
    ldr x9, [x27, #40]
    blr x9
    ldr x9, [sp, #304]
    cmp x9, #48
    b.ne fail
    cmp x0, #1
    b.ne fail
write_digest:
    mov x0, #1
    mov x1, x22
    mov x2, #48
    mov x8, #64
    svc #0
    cmp x0, #48
    b.ne fail
    b success
block:
    // The wire format carries the capability word, 8 native chaining words
    // and exactly 1..8 complete 128-byte blocks of input.
    sub x10, x0, #68
    cbz x10, fail
    tst x10, #127
    b.ne fail
    cmp x10, #1024
    b.hi fail
    ldr w11, [x23], #4
    ldr x12, =0x609528
    str w11, [x12]
    mov x0, x23
    add x1, x23, #64
    lsr x2, x10, #7
    bl dispatcher
    mov x0, #1
    mov x1, x23
    mov x2, #64
    mov x8, #64
    svc #0
    cmp x0, #64
    b.ne fail
    b success
final_context:
    // A four-byte capability word is followed by one complete SHA512_CTX.
    cmp x0, #220
    b.ne fail
    ldr w11, [x23], #4
    ldr x12, =0x609528
    str w11, [x12]
    mov x0, x22
    mov x1, x23
    bl sha384_final
    cmp x0, #1
    b.ne fail
    b write_digest
success:
    mov x0, #0
    b exit
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
