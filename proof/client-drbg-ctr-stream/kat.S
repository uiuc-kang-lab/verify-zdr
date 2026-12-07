// Public AES-256 key (32), IV (16), three plaintext blocks (48), count and alias flag.
.text
.global _start
_start:
    sub sp,sp,#416
    mov x19,sp
    mov x20,#98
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
    add x2,sp,#112
    bl expand
    cbnz x0,failed
    add x0,sp,#48
    ldrb w2,[sp,#96]
    ldrb w8,[sp,#97]
    add x19,sp,#368
    cmp w8,#0
    csel x19,x19,x0,eq
    mov x1,x19
    add x3,sp,#112
    add x4,sp,#32
    bl ctr
    mov x0,#1
    mov x1,x19
    ldrb w20,[sp,#96]
    lsl x20,x20,#4
    mov x2,x20
    mov x8,#64
    svc #0
    cmp x0,x20
    b.ne failed
    mov x0,#0
    b finish
failed:
    mov x0,#65
finish:
    mov x8,#93
    svc #0
