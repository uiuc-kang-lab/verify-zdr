/* Enter the original constructor and chat routine. stdin carries the inherited
   model fd; stdout carries the caller's records, output, and complete zero scans. */
.text
.global _start
_start:
    sub sp,sp,#512
    mov x0,#0
    add x1,sp,#64
    mov x2,#8
    mov x8,#63
    svc #0
    cmp x0,#8
    b.ne failed
    mov x0,#0
    ldr x1,=1192099840
    mov x2,#1
    mov x3,#2
    ldr x4,[sp,#64]
    mov x5,#0
    mov x8,#222
    svc #0
    cmn x0,#4095
    b.hs failed
    mov x20,x0
    mov x0,#0
    mov x1,#0x2000000
    mov x2,#3
    mov x3,#34
    mov x4,#-1
    mov x5,#0
    mov x8,#222
    svc #0
    cmn x0,#4095
    b.hs failed
    mov x26,x0
    add x8,x26,#0xf0,lsl #12
    msr tpidr_el0,x8
    mov x0,x20
    ldr x1,=1192099840
    mov x2,#0x1000000
    add x2,x26,x2
    ldr x3,=3670016              /* 64 * 57344 cache words */
    mov x4,#64
    mov x8,x26
    bl decoder
    ldr x8,[x26]
    cmp x8,#2
    b.ne failed
    add x25,x26,#0x20,lsl #12
    .macro field off, page, len
        add x10,x26,#\page,lsl #12
        ldr x11,=\len
        stp x10,x11,[x25,#\off]
    .endm
    field 0,0x21,4096
    field 16,0x23,512
    field 32,0x25,64
    field 48,0x28,4096
    field 64,0x2d,4096
    field 80,0x40,151936
    mov x24,#0
again:
    add x23,x26,#0x30,lsl #12
    sub x9,x23,#1
    mov x10,#34
    mov w12,#0xac
poison_output:
    strb w12,[x9],#1
    subs x10,x10,#1
    b.ne poison_output
    add x8,x26,#0x32,lsl #12
    ldr x9,=0xa5a5a5a5a5a5a5a5
    stp x9,x9,[x8]
    str x9,[x8,#16]
    add x10,x26,#0x33,lsl #12
    mov x9,#64
    stp x9,x9,[x10]             /* input bytes and prompt tokens */
    mov x9,#32
    str x9,[x10,#16]            /* output byte policy */
    mov x9,#8
    cmp x24,#2
    csel x9,xzr,x9,eq            /* third call asks for zero tokens */
    stp x10,x9,[sp]
    add x10,x26,#0x34,lsl #12
    add x11,x10,#16
    str x11,[x10]
    mov w9,#-1
    mov w12,#9000
    cmp x24,#1
    csel w9,w12,w9,eq            /* actual POLLNVAL for the second call */
    str w9,[x11]
    str x10,[sp,#16]
    mov x0,x26
    mov x1,#0
    mov x2,#0
    adr x3,user
    mov x4,#user_length
    mov x5,x25
    mov x6,x23
    mov x7,#32
    bl chat_bounded
    add x0,x26,#0x32,lsl #12
    mov x1,#24
    bl write_all
    sub x0,x23,#1
    mov x1,#34
    bl write_all
    /* Report one OR of every live reset byte, including all six text slices. */
    mov w12,wzr
    add x0,x26,#104
    ldr x1,=17408
    bl fold_words
    ldp x0,x1,[x26,#64]
    bl fold_words
    ldp x0,x1,[x25]
    lsr x1,x1,#2                 /* byte template */
    bl fold_words
    ldp x0,x1,[x25,#16]
    bl fold_words
    ldp x0,x1,[x25,#32]
    bl fold_words
    ldp x0,x1,[x25,#48]
    bl fold_words
    ldp x0,x1,[x25,#64]
    lsr x1,x1,#2                 /* byte normalization storage */
    bl fold_words
    ldp x0,x1,[x25,#80]
    bl fold_words
    str w12,[sp,#64]
    ldp x9,x10,[x26,#40]
    ldr x11,[x26,#80]
    stp x9,x10,[sp,#72]
    str x11,[sp,#88]
    add x0,sp,#64
    mov x1,#4
    bl write_all
    add x0,sp,#72
    mov x1,#24
    bl write_all
    add x24,x24,#1
    cmp x24,#3
    b.ne again
    mov x0,#0
    b exit
fold_words:
    cbz x1,fold_done
fold_next:
    ldr w8,[x0],#4
    orr w12,w12,w8
    subs x1,x1,#1
    b.ne fold_next
fold_done:
    ret
write_all:
    mov x2,x1
    mov x1,x0
write_more:
    mov x0,#1
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le failed
    add x1,x1,x0
    subs x2,x2,x0
    b.ne write_more
    ret
failed:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
user:
    .ascii "What is 2 + 2?"
.set user_length, .-user
.ltorg
