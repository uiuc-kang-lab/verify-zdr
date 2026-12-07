.text
.global _start
_start:
    sub sp,sp,#1472
    mov x19,sp
next:
    mov x20,x19
    mov x21,#1281
more:
    mov x0,#0
    mov x1,x20
    mov x2,x21
    mov x8,#63
    svc #0
    tbnz x0,#63,fail
    cbz x0,eof
    add x20,x20,x0
    subs x21,x21,x0
    b.ne more
    add x0,x19,#1296
    mov x1,x19
    ldrb w2,[x19,#1280]
    bl edwards_select
    add x20,x19,#1296
    mov x21,#160
write_result:
    mov x0,#1
    mov x1,x20
    mov x2,x21
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le fail
    add x20,x20,x0
    subs x21,x21,x0
    b.ne write_result
    b next
eof:
    cmp x21,#1281
    b.ne fail
    mov x0,#0
    b exit
fail:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
