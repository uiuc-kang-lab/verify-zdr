/* Use the actual accept return. Supply the post-handshake worker's live state,
   then jump into its original request read. The debugger only observes it. */
.text
.global _start
_start:
    sub sp,sp,#0x78,lsl #12
    add x9,sp,#0x70,lsl #12
    msr tpidr_el0,x9
    add x20,sp,#0xa00
    mov x1,x20
    mov x2,#40
read_parameters:
    mov x0,#0
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le failed
    add x1,x1,x0
    subs x2,x2,x0
    b.ne read_parameters
    mov x0,x20
    add x8,x20,#48
    bl listener_accept
    ldr w9,[x20,#48]
    cbnz w9,failed
    add x9,x20,#52
    str x9,[sp,#0x138]
    ldr w0,[x20]
    mov x8,#57
    svc #0
    cbnz x0,failed
    add x9,sp,#0x570
    add x10,x20,#8
    ldp q0,q1,[x10]
    stp q0,q1,[x9,#32]       /* responder receive key */
    add x10,x20,#80
    ldr x11,=0xbae4f8        /* actual read-only Snow vtable */
    stp x10,x11,[x9,#264]
    str wzr,[x9,#280]
    add x29,sp,#0x820
    add x10,sp,#0x50,lsl #12 /* distinct mapped producer */
    add x11,sp,#0x10,lsl #12 /* wire */
    stp x10,x11,[sp,#0x30]
    add x21,sp,#0x20,lsl #12 /* private plaintext; detect overwrites */
    mov x10,#0x4100
    mov w11,#0xa7
paint:
    strb w11,[x21,x10]
    subs x10,x10,#1
    b.pl paint
    add x22,sp,#0x30,lsl #12 /* reply */
    add x23,sp,#0x40,lsl #12 /* encrypted reply */
    mov x25,#16392
    mov x28,#61440
    b worker+0x500            /* 0xb05c78; through read_frame and service */
failed:
    mov x0,#77
    mov x8,#93
    svc #0
.ltorg
