// Read a starting chaining value and complete blocks. The input ends on the
// last byte of a readable mapping, immediately before an inaccessible page.
.text
.global _start
_start:
    sub sp, sp, #80
    mov x19, sp
    mov x20, #72
    bl read_all
    ldp w22, w23, [sp]
    cbz w22, fail
    cmp w22, #256
    b.hi fail
    lsl x24, x22, #7
    add x25, x24, #4095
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
    sub x25, x26, x24
    mov x19, x25
    mov x20, x24
    bl read_all
    ldr x9, =0x609528
    str w23, [x9]
    add x0, sp, #8
    mov x1, x25
    mov x2, x22
    bl dispatcher
    mov x0, #1
    add x1, sp, #8
    mov x2, #64
    mov x8, #64
    svc #0
    cmp x0, #64
    cset w0, ne
    b finish
read_all:
    mov x0, xzr
    mov x1, x19
    mov x2, x20
    mov x8, #63
    svc #0
    cmp x0, #1
    b.lt fail
    add x19, x19, x0
    subs x20, x20, x0
    b.ne read_all
    ret
fail:
    mov x0, #1
finish:
    mov x8, #93
    svc #0
