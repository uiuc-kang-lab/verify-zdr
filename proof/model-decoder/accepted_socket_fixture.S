/* Invoke the linked VsockListener::accept and frame writer. The harness maps
   the returned owned stream into the same pointer shape as the service call. */
.text
.global _start
_start:
    sub sp,sp,#0x12,lsl #12
    add x9,sp,#0x11,lsl #12
    msr tpidr_el0,x9
    mov x19,sp
    add x20,sp,#256
    mov x1,x19
    mov x2,#16
    bl read_all
    ldr x22,[x19,#8]
    mov x1,x20
    mov x2,x22
    bl read_all
    add x8,x19,#32
    mov x0,x19
    bl listener_accept
    ldr w9,[x19,#32]
    cbnz w9,fail
    ldr w23,[x19,#36]
    ldr w0,[x19]
    mov x8,#57
    svc #0
    add x0,x19,#72
    add x1,x19,#36
    add x2,x19,#96
    mov x3,#64
    mov x4,#64
    bl checked_read
    ldrb w8,[x19,#72]
    cbnz w8,fail
    ldr x8,[x19,#80]
    cmp x8,#35
    b.ne fail
    ldr w9,[x19,#4]
    cbz w9,frame_call
    mov w9,#1024
    str w9,[x19,#64]
    mov w0,w23
    mov w1,#1
    mov w2,#7
    add x3,x19,#64
    mov w4,#4
    mov x8,#208
    svc #0
    cbnz x0,fail
    mov w0,w23
    mov w1,#4
    mov w2,#0x800
    mov x8,#25
    svc #0
    cbnz x0,fail
frame_call:
    add x0,x19,#36
    mov x1,x20
    mov x2,x22
    mov x3,#61466
    bl frame
    str w0,[x19,#40]
    cmp w0,#255
    b.ne report
    add x0,x19,#72
    add x1,x19,#36
    add x2,x19,#144
    mov x3,#32
    mov x4,#32
    bl checked_read
    ldrb w8,[x19,#72]
    cbnz w8,fail
    ldr x8,[x19,#80]
    cmp x8,#32
    b.ne fail
report:
    mov x0,#1
    add x1,x19,#36
    mov x2,#8
    mov x8,#64
    svc #0
    cmp x0,#8
    b.ne fail
    mov x0,#1
    add x1,x19,#96
    mov x2,#35
    mov x8,#64
    svc #0
    cmp x0,#35
    b.ne fail
    ldr w8,[x19,#40]
    cmp w8,#255
    b.ne good
    mov x0,#1
    add x1,x19,#144
    mov x2,#32
    mov x8,#64
    svc #0
    cmp x0,#32
    b.ne fail
good:
    mov x0,#0
    b exit
read_all:
    cbz x2,read_end
    mov x0,#0
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le fail
    add x1,x1,x0
    sub x2,x2,x0
    b read_all
read_end:
    ret
fail:
    mov x0,#77
exit:
    mov x8,#93
    svc #0
