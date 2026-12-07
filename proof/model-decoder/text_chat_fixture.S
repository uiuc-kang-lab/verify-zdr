/* True chat entry; all bounded work slices, reset cache, policy and musl thread
   area are mapped. The host may supply a recorded generation outcome at BL. */
.text
.global _start
_start:
    sub sp, sp, #512
    add x19, sp, #64
    mov x20, #32
    mov x22, #0
    bl read_all
    ldr x22, [sp, #88]
    add x19, sp, #64
    mov x20, #48
    bl read_all                    /* outlen / output cap / budget / fd / prompt cap / input cap */
    mov x0, #0x41000000
    mov x1, #0x2000000
    mov x2, #3
    mov x3, #34
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    mov x26,#0x41000000
    cmp x0,x26
    b.ne bad
    mov x9,#64
    str x9,[x26,#96]
    mov x10,#0x1000000
    add x10,x26,x10
    str x10,[x26,#64]
    mov x10,#57344
    mul x10,x9,x10
    str x10,[x26,#72]
    add x5,x26,#0x20,lsl #12
    .macro field off, page, len
        add x10,x26,#\page,lsl #12
        ldr x11,=\len
        stp x10,x11,[x5,#\off]
    .endm
    field 0,0x21,4096
    field 16,0x23,512
    field 32,0x25,64
    field 48,0x28,4096
    field 64,0x2d,4096
    field 80,0x40,151936
    add x6,x26,#0x30,lsl #12
    ldr x7,[sp,#64]
    mov w9,#0xac
    sturb w9,[x6,#-1]
    strb w9,[x6,x7]
    mov x11,#0
    cbz x7,output_ready
poison:
    strb w9,[x6,x11]
    add x11,x11,#1
    cmp x11,x7
    b.lo poison
output_ready:
    add x8,x26,#0x32,lsl #12
    ldr x9,=0xa5a5a5a5a5a5a5a5
    stp x9,x9,[x8]
    str x9,[x8,#16]
    add x10,x26,#0x33,lsl #12
    ldr x11,[sp,#104]
    ldr x12,[sp,#96]
    ldr x13,[sp,#72]
    stp x11,x12,[x10]
    str x13,[x10,#16]
    ldr x11,[sp,#80]
    stp x10,x11,[sp]
    add x10,x26,#0x34,lsl #12
    add x11,x10,#16
    str x11,[x10]
    ldr x12,[sp,#88]
    str w12,[x11]
    str x10,[sp,#16]
    add x10,x26,#0xf0,lsl #12
    msr tpidr_el0,x10
    mov x0,x26
    mov x1,#0
    mov x2,#0
    add x3,x26,#0x35,lsl #12
    mov w10,#0x6948
    strh w10,[x3]
    mov x4,#2
    bl chat_bounded
    mov x0,#0
    b exit
read_all:
    mov x0,x22
    mov x1,x19
    mov x2,x20
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le bad
    add x19,x19,x0
    subs x20,x20,x0
    b.ne read_all
    ret
bad: mov x0,#2
exit: mov x8,#93
    svc #0
.ltorg
