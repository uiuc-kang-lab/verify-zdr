// Fixed records are an operation byte and 160 bytes. The setter is called
// twice on the same object, first with the input and then with the zero key.
.text
.global _start
_start:
    sub sp,sp,#320
    mov x19,sp
next:
    add x20,x19,#144
    mov x21,#161
read_more:
    mov x0,#0
    mov x1,x20
    mov x2,x21
    mov x8,#63
    svc #0
    tbnz x0,#63,bad
    cbz x0,eof
    add x20,x20,x0
    subs x21,x21,x0
    b.ne read_more
    ldrb w9,[x19,#144]
    cbnz w9,projection
    mov x0,x19
    add x1,x19,#145
    mov x2,#32
    bl snow_set
    mov x1,x19
    mov x2,#64
    bl emit
    mov x0,x19
    ldr x1,=0x202d38
    mov x2,#32
    bl snow_set
    mov x1,x19
    mov x2,#64
    bl emit
    b next
projection:
    cmp w9,#1
    b.ne bad
    // The unaligned input record is copied to aligned field-element storage.
    add x0,x19,#145
    sub sp,sp,#160
    mov x1,sp
    mov x2,#10
copy:
    ldr q0,[x0],#16
    str q0,[x1],#16
    subs x2,x2,#1
    b.ne copy
    mov x0,sp
    add x8,x19,#64
    bl edwards_to_montgomery
    add sp,sp,#160
    add x1,x19,#64
    mov x2,#32
    bl emit
    b next
emit:
    mov x0,#1
    mov x8,#64
    svc #0
    cmp x0,x2
    b.ne bad
    ret
eof:
    cmp x21,#161
    b.ne bad
    mov x0,#0
    b exit
bad:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
