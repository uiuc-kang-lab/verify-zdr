// Drive the production Rust continuation with the compiler's successful
// HashBytes return layout. The 48 output bytes start after its Option tag.
.text
.global _start
_start:
    sub sp, sp, #272
    mov x24, sp
    mov x0, xzr
    mov x1, sp
    mov x2, #80
    mov x8, #63
    svc #0
    cmp x0, #80
    b.ne fail
    add x19, sp, #208
    mov w11, #0xa5
    mov x12, #49
    mov x13, x19
fill:
    strb w11, [x13], #1
    subs x12, x12, #1
    b.ne fill
    adr x9, verify
    str x9, [sp, #152]
    mov x20, sp
    add x29, sp, #144
    b nitro+56
verify:
    add x9, x24, #192
    cmp sp, x9
    b.ne fail
    mov x0, #1
    add x1, x24, #208
    mov x2, #49
    mov x8, #64
    svc #0
    cmp x0, #49
    cset w0, ne
    b exit
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
