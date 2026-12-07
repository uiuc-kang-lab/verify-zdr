/* Invoke native push once, with arbitrary legal saved state supplied by the
   test and the ID for exactly one vocabulary byte. Return the complete raw
   Result, decoder, output and surrounding canaries. */
.text
.global _start
_start:
    sub sp, sp, #96
    ldr x19, =0xa5a5a5a5a5a5a5a5
next_case:
    add x20, sp, #64
    mov x21, #16
read_more:
    mov x0, #0
    mov x1, x20
    mov x2, x21
    mov x8, #63
    svc #0
    cbz x0, eof
    tbnz x0, #63, bad
    add x20, x20, x0
    subs x21, x21, x0
    b.ne read_more
    stp x19, x19, [sp]
    stp x19, x19, [sp, #16]
    stp x19, x19, [sp, #32]
    stp x19, x19, [sp, #48]
    ldr w9, [sp, #64]
    str x9, [sp, #24]
    ldr w9, [sp, #68]
    str w9, [sp, #32]
    add x0, sp, #24
    ldr w1, [sp, #72]
    add x2, sp, #48
    ldr w3, [sp, #76]
    mov x4, #1
    mov x8, sp
    bl token_push
    mov x20, sp
    mov x21, #64
write_more:
    mov x0, #1
    mov x1, x20
    mov x2, x21
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le bad
    add x20, x20, x0
    subs x21, x21, x0
    b.ne write_more
    b next_case
eof:
    cmp x21, #16
    b.ne bad
    mov x0, #0
    b exit
bad:
    mov x0, #2
exit:
    mov x8, #93
    svc #0
.ltorg
