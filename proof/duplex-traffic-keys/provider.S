/* One public vector per record: u64 count, public fixture key[32], input.
   On success emit exactly the ordinary return buffer. All I/O descriptors
   and the two payload buffers belong to this guest. */
.text
.global _start
_start:
    sub sp, sp, #34, lsl #12
    mov x28, sp
    add x19, sp, #64
    mov x20, #8
    bl read_all
    ldr x27, [sp, #64]
next:
    cbz x27, done
    add x19, sp, #64
    mov x20, #40
    bl read_all
    ldr x21, [sp, #64]
    mov w9, #61466
    cmp x21, x9
    b.hi failure
    cmp x21, #9
    b.lo failure
    add x22, sp, #1, lsl #12
    add x23, sp, #17, lsl #12
    mov x19, x22
    mov x20, x21
    bl read_all
.if SEALED
    add x24, x21, #16
.else
    cmp x21, #25
    b.lo failure
    sub x24, x21, #16
.endif
.if CLIENT
    add x9, sp, #320
    mov x10, #0x0d50
    movk x10, #0x005f, lsl #16
    stp x9, x10, [sp, #176]
    str x24, [sp]
    add x0, sp, #128
    add x1, sp, #72
    mov x2, xzr
    mov x3, sp
    mov x4, xzr
    mov x5, x22
    mov x6, x21
    mov x7, x23
    bl provider
.if SEALED
    cmp x0, x24
.else
    cmp w0, #1
    b.ne failure
    cmp x1, x24
.endif
.else
    add x0, sp, #72
    mov x1, xzr
    mov x2, sp
    mov x3, xzr
    mov x4, x22
    mov x5, x21
    mov x6, x23
    mov x7, x24
    add x8, sp, #224
    bl provider
.if SEALED
    cmp x0, x24
.else
    ldrb w9, [sp, #224]
    cbnz w9, failure
    ldr x9, [sp, #232]
    cmp x9, x24
.endif
.endif
    b.ne failure
    mov x19, x23
    mov x20, x24
    bl write_all
    sub x27, x27, #1
    b next
read_all:
    mov x25, #0
    b io
write_all:
    mov x25, #1
io:
    mov x0, x25
    mov x1, x19
    mov x2, x20
    add x8, x25, #63
    svc #0
    cmp x0, #0
    b.le failure
    add x19, x19, x0
    subs x20, x20, x0
    b.ne io
    ret
done:
    mov x0, #0
    b exit
failure:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
