.text
.global _start
_start:
    sub sp,sp,#416
    mov x19,sp
    mov x20,#82
read_more:
    mov x0,#0
    mov x1,x19
    mov x2,x20
    mov x8,#63
    svc #0
    cmp x0,#1
    b.lt failed
    add x19,x19,x0
    subs x20,x20,x0
    b.ne read_more
    mov x0,sp
    mov w1,#256
    add x2,sp,#96
    bl expand
    cbnz x0,failed
    add x0,sp,#32
    ldrb w2,[sp,#80]
    ldrb w19,[sp,#81]
    add x20,sp,#352
    cmp w19,#0
    csel x20,x20,x0,eq
    mov x1,x20
    add x3,sp,#96
    mov w4,#1
    bl ecb
    mov x0,#1
    add x1,sp,#96
    mov x2,#244
    mov x8,#64
    svc #0
    cmp x0,#244
    b.ne failed
    mov x0,#1
    mov x1,x20
    ldrb w2,[sp,#80]
    mov x8,#64
    svc #0
    ldrb w2,[sp,#80]
    cmp x0,x2
    b.ne failed
    mov x0,#0
    b finish
failed:
    mov x0,#65
finish:
    mov x8,#93
    svc #0
