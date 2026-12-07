/* Each command supplies length, destination nibble and source nibble, followed
   by the source bytes.  Return the destination with its surrounding canaries
   and the original source.  Stack offsets keep all tested ranges disjoint. */
.text
.global _start
_start:
    sub sp,sp,#35,lsl #12
next:
    mov x19,sp
    mov x20,#24
    mov x24,#0
    bl io
    ldp x21,x22,[sp]
    cmn x21,#1
    b.eq done
    ldr x23,[sp,#16]
    add x26,sp,#1,lsl #12
    add x26,x26,x23
    add x27,sp,#18,lsl #12
    add x25,x27,#16
    add x25,x25,x22
    mov x19,x26
    mov x20,x21
    bl io
    mov x9,x27
    add x10,x21,#48
    mov w11,#0xa5
fill:
    strb w11,[x9],#1
    subs x10,x10,#1
    b.ne fill
    mov x0,x25
    mov x1,x26
    mov x2,x21
    bl memcpy
    cmp x0,x25
    b.ne failure
    mov x24,#1
    mov x19,x27
    add x20,x21,#48
    bl io
    mov x19,x26
    mov x20,x21
    bl io
    b next
io:
    cbz x20,io_done
again:
    mov x0,x24
    mov x1,x19
    mov x2,x20
    add x8,x24,#63
    svc #0
    cmp x0,#0
    b.le failure
    add x19,x19,x0
    subs x20,x20,x0
    b.ne again
io_done:
    ret
failure:
    mov x0,#1
    b exit
done:
    mov x0,#0
exit:
    mov x8,#93
    svc #0
