/* Normal chat entry on a mapped decoder and disjoint, caller-owned slices.
   The debugger observes the original formatter and tokenizer call boundaries. */
.text
.global _start
_start:
    sub sp,sp,#256
    mov x0,#0x41000000
    mov x1,#0x2000000
    mov x2,#3
    mov x3,#34
    mov x4,#-1
    mov x5,#0
    mov x8,#222
    svc #0
    mov x26,#0x41000000
    cmp x0,x26
    b.ne bad
    add x19,sp,#64
    mov x20,#40
    bl read_all
    add x19,x26,#0x300,lsl #12
    ldr x20,[sp,#72]
    bl read_all
    add x19,x26,#0x308,lsl #12
    ldr x20,[sp,#80]
    bl read_all
    /* Native reset sees the canonical allocation for a one-position cache. */
    mov x9,#1
    str x9,[x26,#96]
    add x9,x26,#0x400,lsl #12
    str x9,[x26,#64]
    mov x9,#57344
    str x9,[x26,#72]
    add x5,x26,#0x20,lsl #12
    .macro field off,page,len
    add x9,x26,#\page,lsl #12
    ldr x10,=\len
    stp x9,x10,[x5,#\off]
    .endm
    add x9,x26,#0x22,lsl #12
    ldr x10,[sp,#88]
    stp x9,x10,[x5]
    mov x11,#0xa5
    sturb w11,[x9,#-1]
    strb w11,[x9,x10]
    cbz x10,poisoned
poison:
    strb w11,[x9],#1
    subs x10,x10,#1
    b.ne poison
poisoned:
    field 16,0x30,2048
    field 32,0x34,256
    field 48,0x40,131072
    field 64,0xe0,131072
    field 80,0x110,151936
    add x6,x26,#0x210,lsl #12
    mov x7,#16
    add x8,x26,#0x212,lsl #12
    mov x9,#-1
    stp x9,x9,[x8]
    str x9,[x8,#16]
    add x9,sp,#112
    ldr x10,[sp,#96]
    mov x11,#2048
    mov x12,#61440
    stp x10,x11,[x9]
    str x12,[x9,#16]
    mov x10,#1
    stp x9,x10,[sp]
    add x11,sp,#144
    str x11,[sp,#16]
    add x12,sp,#160
    str x12,[x11]
    mov w13,#-1
    str w13,[x12]
    add x9,x26,#0x200,lsl #12
    msr tpidr_el0,x9
    mov x0,x26
    ldr x9,[sp,#64]
    add x1,x26,#0x300,lsl #12
    cmp x9,#0
    csel x1,xzr,x1,eq
    ldr x2,[sp,#72]
    add x3,x26,#0x308,lsl #12
    ldr x4,[sp,#80]
    bl chat_bounded
    mov x0,#0
    b exit
read_all:
    cbz x20,done
read_more:
    mov x0,#0
    mov x1,x19
    mov x2,x20
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le bad
    add x19,x19,x0
    subs x20,x20,x0
    b.ne read_more
done: ret
bad: mov x0,#2
exit: mov x8,#93
    svc #0
.ltorg
