// Continue the original connect return with its live Established and StreamIo.
// The CLI uses the all-zero eight-byte ID. The harness supplies just the request
// body and private buffer capacities at the ordinary effects::request boundary.
connect_return:
    mov x29,sp
    sub sp,sp,#33,lsl #12
    add x1,sp,#0x50
    mov x2,#8
    bl body_read
    ldr x20,[sp,#0x50]
    cmp x20,#96
    b.hi fail
    add x1,sp,#0x100
    mov x2,x20
    bl body_read
    add x0,x29,#1,lsl #12
    add x0,x0,#0xe90
    add x1,x29,#0x620
    add x2,sp,#0x40
    str xzr,[x2]
    add x3,sp,#0x100
    mov x4,x20
    add x5,sp,#0x200
    add x6,x20,#9
    add x7,sp,#0x300
    add x8,sp,#0x90
    add x9,x20,#25
    add x10,sp,#1,lsl #12
    stp x9,x10,[sp]
    mov x9,#61466
    add x10,sp,#17,lsl #12
    stp x9,x10,[sp,#16]
    mov x9,#61450
    str x9,[sp,#32]
    ldr x16,=0x383ef8
    blr x16
    add x1,sp,#0x90
    mov x2,#24
    bl emit
    ldrb w9,[sp,#0x90]
    cbnz w9,client_done
    ldr x2,[sp,#0xa0]
    add x1,sp,#17,lsl #12
    bl emit
client_done:
    mov x0,#0
    b exit
body_read:
    cbz x2,body_done
    mov x0,#0
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le fail
    add x1,x1,x0
    subs x2,x2,x0
    b.ne body_read
body_done:
    ret
