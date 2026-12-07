/* Run the candidate's complete native attention on sparse public K/V records.
   Input is (position, layer); output is the 2,048-word result and canaries. */
.text
.global _start
_start:
    sub sp, sp, #5, lsl #12
    mov x0, #0
    add x1, sp, #88
    mov x2, #16
    mov x8, #63
    svc #0
    cmp x0, #16
    b.ne failed
    ldp x19, x20, [sp, #88]
    cmp x19, #2048
    b.hs failed
    cmp x20, #28
    b.hs failed
    add x21, x19, #1
    mov x9, #57344
    mul x23, x21, x9
    mov x0, #0
    lsl x1, x23, #2
    mov x2, #3
    mov x3, #0x22
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    cmn x0, #4095
    b.hs failed
    mov x24, x0
    add x10, x24, x20, lsl #13
    mov x11, #0
    adr x12, patterns
    mov x15, #229376
record:
    and x13, x11, #3
    add x13, x12, x13, lsl #13
    mov x14, x10
    mov x16, #256
copy_pair:
    ldp q0, q1, [x13], #32
    stp q0, q1, [x14], #32
    subs x16, x16, #1
    b.ne copy_pair
    add x10, x10, x15
    add x11, x11, #1
    cmp x11, x21
    b.ne record
    mov x4, #2048
    str x4, [sp]
    add x0, sp, #16
    mov x1, x20
    mov x2, x19
    mov x8, #28
    stp x8, x21, [x0]
    stp x4, x24, [x0, #32]
    stp x23, x23, [x0, #48]
    mov w8, #1
    strb w8, [x0, #64]
    adr x3, queries
    add x5, sp, #112
    mov x6, #2048
    add x7, x5, #2, lsl #12
    add x7, x7, #16
    mov x22, x7
    mov x9, #0x91ac
    stur x9, [x7, #-8]
    add x10, x7, #2, lsl #12
    str x9, [x10]
    bl attention
    cmp w0, #255
    b.ne failed
    sub x1, x22, #8
    mov x2, #8208
write_result:
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le failed
    add x1, x1, x0
    subs x2, x2, x0
    b.ne write_result
    mov x0, #0
    b finish
failed:
    mov x0, #1
finish:
    mov x8, #93
    svc #0

.balign 16
queries:
    .incbin "queries.bin"
patterns:
    .incbin "patterns.bin"
