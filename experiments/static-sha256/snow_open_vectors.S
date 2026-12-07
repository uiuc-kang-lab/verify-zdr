/* Invoke the selected Snow decrypt method on separate, caller-owned buffers. */
.text
.global _start
_start:
    sub sp,sp,#36,lsl #12
next:
    mov x19,sp
    mov x20,#64
    mov x24,#0
    bl io
    ldr x21,[sp,#48]
    ldr x22,[sp,#56]
    ldr x23,[sp,#40]
    cmp x21,#0
    b.eq exit_ok
    add x19,sp,#1,lsl #12
    mov x20,x23
    bl io
    add x19,sp,#2,lsl #12
    add x20,x21,#16
    bl io
    add x19,sp,#19,lsl #12
    add x20,x22,#2
    mov w9,#0xa5
1:  strb w9,[x19],#1
    subs x20,x20,#1
    b.ne 1b
    mov x9,#-1
    stp x9,x9,[sp,#80]
    mov x0,sp
    ldr x1,[sp,#32]
    add x2,sp,#1,lsl #12
    mov x3,x23
    add x4,sp,#2,lsl #12
    add x5,x21,#16
    add x6,sp,#19,lsl #12
    add x6,x6,#1
    mov x7,x22
    add x8,sp,#80
    bl snow_open
    mov x24,#1
    add x19,sp,#80
    mov x20,#16
    bl io
    add x19,sp,#19,lsl #12
    add x20,x22,#2
    bl io
    add x19,sp,#2,lsl #12
    add x20,x21,#16
    bl io
    b next
io:
    cbz x20,io_done
io_more:
    mov x0,x24
    mov x1,x19
    mov x2,x20
    add x8,x24,#63
    svc #0
    cmp x0,#0
    b.le failure
    add x19,x19,x0
    subs x20,x20,x0
    b.ne io_more
io_done:
    ret
failure:
    mov x0,#1
    b exit
exit_ok:
    mov x0,#0
exit:
    mov x8,#93
    svc #0
.ltorg
