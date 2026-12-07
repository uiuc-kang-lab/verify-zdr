// Read repeated little-endian (record length, T1[32], record).
// Emit canaries, retired object, returned size, source and protected record.
.text
.global _start
_start:
    sub sp, sp, #33, lsl #12
    mov x28, sp
again:
    add x25, x28, #64
    mov x26, #40
    mov x27, #1
    bl read_all
    ldr x21, [x28, #64]
    cmp x21, #9
    b.lo fail
    mov x9, #61449
    cmp x21, x9
    b.hi fail
    add x22, x28, #1024
    add x23, x28, #17, lsl #12
    and x9, x21, #15
    add x22, x22, x9
    ubfx x9, x21, #4, #4
    add x23, x23, x9
    add x24, x21, #16
    mov x25, x22
    mov x26, x21
    mov x27, #0
    bl read_all
    add x9, x28, #259
    mov x10, #-1
    stp x10, x10, [x9]
    stp x10, x10, [x9, #16]
    mov x10, #0x0d50
    movk x10, #0x005f, lsl #16
    stp x9, x10, [x28, #176]
    mov w9, #0x9a
    sturb w9, [x23, #-1]
    mov w9, #0xc7
    strb w9, [x23, x24]
    str x24, [sp]
    add x0, x28, #128
    add x1, x28, #72
    mov x2, xzr
    mov x3, x28
    mov x4, xzr
    mov x5, x22
    mov x6, x21
    mov x7, x23
    bl client_seal
    str x0, [x28, #296]
    ldurb w9, [x23, #-1]
    strb w9, [x28, #257]
    ldrb w9, [x23, x24]
    strb w9, [x28, #258]
    add x25, x28, #257
    mov x26, #34
    bl write_all
    add x25, x28, #296
    mov x26, #8
    bl write_all
    mov x25, x22
    mov x26, x21
    bl write_all
    mov x25, x23
    mov x26, x24
    bl write_all
    b again
read_all:
    mov x0, #0
    mov x1, x25
    mov x2, x26
    mov x8, #63
    svc #0
    tbnz x0, #63, fail
    cbz x0, exhausted
    mov x27, #0
    add x25, x25, x0
    subs x26, x26, x0
    b.ne read_all
    ret
write_all:
    mov x0, #1
    mov x1, x25
    mov x2, x26
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le fail
    add x25, x25, x0
    subs x26, x26, x0
    b.ne write_all
    ret
exhausted:
    cbz x27, fail
    mov x0, #0
    b exit
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
