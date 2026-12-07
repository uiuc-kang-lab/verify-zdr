/* Load the real model and enter the service with fresh test channel keys for
   each request. stdin contains a model fd, frame count and authenticated frames. */
.text
.global _start
_start:
    sub sp,sp,#256
    add x1,sp,#64
    mov x2,#16
    bl read_all
    ldp x4,x27,[sp,#64]
    mov x0,#0
    ldr x1,=1192099840
    mov x2,#1
    mov x3,#2
    mov x5,#0
    mov x8,#222
    svc #0
    cmn x0,#4095
    b.hs failed
    mov x20,x0
    mov x0,#0
    mov x1,#0x1d000000
    mov x2,#3
    mov x3,#34
    mov x4,#-1
    mov x5,#0
    mov x8,#222
    svc #0
    cmn x0,#4095
    b.hs failed
    mov x26,x0
    add x8,x26,#0x700,lsl #12
    msr tpidr_el0,x8
    mov x0,x20
    ldr x1,=1192099840
    mov x2,#0x1000000
    add x2,x26,x2
    mov x3,#0x07000000       /* 2048 * 57344 cache words */
    mov x4,#2048
    mov x8,x26
    bl decoder
    ldr x8,[x26]
    cmp x8,#2
    b.ne failed
    add x25,x26,#0x11,lsl #12
    add x25,x25,#0x68
    .macro field off, page, len
        add x10,x26,#\page,lsl #12
        ldr x11,=\len
        stp x10,x11,[x25,#\off]
    .endm
    field 0,0x20,32768
    field 16,0x30,2048
    field 32,0x33,256
    field 48,0x100,131072
    field 64,0x200,131072
    field 80,0x300,151936
    add x23,x26,#0x400,lsl #12   /* channel, gate, fd, result, cipher receiver */
    add x9,x23,#512
    str x9,[x25,#96]
    add x9,x23,#576
    ldr x10,=0xbae4f8           /* linked RELRO Snow ChaChaPoly vtable */
    stp x9,x10,[x23,#264]
again:
    cbz x27,done
    add x1,sp,#64
    mov x2,#16
    bl read_all
    ldp x22,x9,[sp,#64]
    cmp x22,#128
    b.hi failed
    str w9,[x23,#512]
    mov x1,x23
    mov x2,#64
    bl read_all                  /* send and receive keys */
    add x1,x26,#0x410,lsl #12
    mov x2,x22
    bl read_all
    str wzr,[x23,#280]           /* each request owns a fresh channel and gate */
    str wzr,[x23,#520]
    ldr x9,=0xa5a5a5a5a5a5a5a5
    str x9,[x23,#536]
    str x9,[x23,#544]
    add x1,x26,#0x430,lsl #12   /* entire plaintext allocation plus guards */
    mov w2,#0xad
    ldr x3,=61452
    bl paint
    add x1,x26,#0x450,lsl #12
    mov w2,#0xce
    ldr x3,=61468
    bl paint
    add x8,x26,#0x450,lsl #12
    add x8,x8,#1
    ldr x9,=61450
    stp x9,x8,[sp]
    ldr x9,=61466
    ldr x10,=16392
    stp x9,x10,[sp,#16]
    mov x9,#61440
    str x9,[sp,#32]
    add x0,x23,#520
    mov x1,x23
    mov x2,x26
    add x3,x26,#0x410,lsl #12
    mov x4,x22
    add x5,x26,#0x420,lsl #12
    sub x6,x22,#16
    add x7,x26,#0x430,lsl #12
    add x7,x7,#1
    add x8,x23,#536
    bl serve
    add x1,x23,#536
    mov x2,#16
    bl write_all
    add x1,x23,#520
    mov x2,#4
    bl write_all
    add x1,x23,#280
    mov x2,#3
    bl write_all
    add x1,x23,#576
    mov x2,#32
    bl write_all
    add x1,x26,#0x420,lsl #12
    sub x2,x22,#16
    bl write_all
    add x1,x26,#0x430,lsl #12
    ldr x2,=61452
    bl write_all
    add x1,x26,#0x450,lsl #12
    ldr x2,=61468
    bl write_all
    sub x27,x27,#1
    b again
done:
    mov x0,#0
    b exit
paint:
    strb w2,[x1],#1
    subs x3,x3,#1
    b.ne paint
    ret
read_all:
    mov x0,#0
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le failed
    add x1,x1,x0
    subs x2,x2,x0
    b.ne read_all
    ret
write_all:
    mov x0,#1
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le failed
    add x1,x1,x0
    subs x2,x2,x0
    b.ne write_all
    ret
failed:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
.ltorg
