// Read a message ending immediately before an inaccessible page.
.text
.global _start
_start:
    sub sp, sp, #288
    mov x19, sp
    mov x20, #8
    bl read_all
    ldp w22, w23, [sp]
    cmp x22, #9, lsl #12
    b.hi fail
    add x25, x22, #4095
    and x25, x25, #-4096
    mov x0, xzr
    add x1, x25, #1, lsl #12
    mov x2, #3
    mov x3, #0x22
    mov x4, #-1
    mov x5, xzr
    mov x8, #222
    svc #0
    tbnz x0, #63, fail
    add x26, x0, x25
    mov x0, x26
    mov x1, #4096
    mov x2, xzr
    mov x8, #226
    svc #0
    cbnz x0, fail
    sub x25, x26, x22
    mov x19, x25
    mov x20, x22
    bl read_all
    ldr x9, =0x609528
    str w23, [x9]
    add x0, sp, #16
    bl sha384_init
    cmp x0, #1
    b.ne fail
    add x0, sp, #16
    mov x1, x25
    mov x2, x22
    bl sha384_update
    cmp x0, #1
    b.ne fail
    add x0, sp, #232
    add x1, sp, #16
    bl sha384_final
    cmp x0, #1
    b.ne fail
    mov x0, #1
    add x1, sp, #232
    mov x2, #48
    mov x8, #64
    svc #0
    cmp x0, #48
    cset w0, ne
    b finish
read_all:
    cbz x20, done
again:
    mov x0, xzr
    mov x1, x19
    mov x2, x20
    mov x8, #63
    svc #0
    cmp x0, #1
    b.lt fail
    add x19, x19, x0
    subs x20, x20, x0
    b.ne again
done:
    ret
fail:
    mov x0, #1
finish:
    mov x8, #93
    svc #0
