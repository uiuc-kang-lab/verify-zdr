/* Execute the selected core validator with a read-only input page between two
   inaccessible pages. Requests choose a start or end boundary and alignment. */
.text
.global _start
_start:
    sub sp, sp, #224
    mov x0, #0
    mov x1, #12288
    mov x2, #0
    mov x3, #34
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    tbnz x0, #63, bad
    add x19, x0, #1, lsl #12
    ldr x23, =0xa5a5a5a5a5a5a5a5
next:
    mov x24, sp
    mov x25, #152
read_more:
    mov x0, #0
    mov x1, x24
    mov x2, x25
    mov x8, #63
    svc #0
    cbz x0, eof
    tbnz x0, #63, bad
    add x24, x24, x0
    subs x25, x25, x0
    b.ne read_more
    mov x0, x19
    mov x1, #4096
    mov x2, #3
    mov x8, #226
    svc #0
    cbnz x0, bad
    ldr w21, [sp]
    cmp x21, #144
    b.hi bad
    ldr w9, [sp,#4]
    tbnz w9, #8, right
    and x9, x9, #15
    add x20, x19, x9
    b position
right:
    add x20, x19, #4096
    sub x20, x20, x21
position:
    cbz x21, protect
    add x9, sp, #8
    mov x10, x20
    mov x11, x21
copy:
    ldrb w12, [x9], #1
    strb w12, [x10], #1
    subs x11, x11, #1
    b.ne copy
protect:
    mov x0, x19
    mov x1, #4096
    mov x2, #1
    mov x8, #226
    svc #0
    cbnz x0, bad
    stp x23,x23,[sp,#152]
    stp x23,x23,[sp,#168]
    stp x23,x23,[sp,#184]
    stp x23,x23,[sp,#200]
    mov x0, x20
    mov x1, x21
    add x8, sp, #168
    bl core_utf8
    str x20,[sp,#152]
    mov x24, #64
    add x25, sp, #152
write_more:
    mov x0, #1
    mov x1, x25
    mov x2, x24
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le bad
    add x25, x25, x0
    subs x24, x24, x0
    b.ne write_more
    b next
eof:
    cmp x25, #152
    b.ne bad
    mov x0, #0
    b exit
bad:
    mov x0, #2
exit:
    mov x8, #93
    svc #0
.ltorg
