/* Real constructor and repeated public generate calls on the same decoder.
   A 64-byte fixture row contains five u64 arguments then five prompt u32s. */
.text
.global _start
_start:
    sub sp, sp, #1024
    add x13, sp, #800
    sub x14, x13, #0xc8
    stp xzr, xzr, [x14, #0x28]
    str xzr, [x14, #0x38]
    msr tpidr_el0, x13
    add x1, sp, #64
    mov x2, #16
    bl read_all
    mov x0, #0
    ldr x1, =1192099840
    mov x2, #1
    mov x3, #2
    ldr x4, [sp, #64]
    mov x5, #0
    mov x8, #222
    svc #0
    cmn x0, #4095
    b.hs failure
    mov x20, x0
    mov x0, #0
    mov x1, #2097152
    mov x2, #3
    mov x3, #34
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    cmn x0, #4095
    b.hs failure
    mov x19, x0
    add x23, x19, #32, lsl #12  /* 4 * 57344 cache words */
    add x22, x19, #288, lsl #12 /* vocabulary logits */
    add x21, x19, #448, lsl #12 /* caller output; four words */
    add x24, sp, #352            /* completion or error */
    ldr x26, [sp, #72]           /* remaining calls */
    mov x0, x20
    ldr x1, =1192099840
    mov x2, x23
    ldr x3, =229376
    mov x4, #4
    mov x8, x19
    bl decoder
    ldr x8, [x19]
    cmp x8, #2
    b.ne failure
.Lcase:
    add x1, sp, #128
    mov x2, #64
    bl read_all
    /* Set data owners to a nonzero bit pattern independently of previous calls. */
    ldr w2, =0x77777777
    add x0, x19, #104
    ldr x1, =17408
    bl fill
    mov x0, x23
    ldr x1, =229376
    bl fill
    mov x0, x22
    ldr x1, =151936
    bl fill
    mov x0, x21
    mov x1, #4
    bl fill
    sub x8, x21, #8
    str w2, [x8]
    str w2, [x21, #16]
    str w2, [x22, #-4]
    ldr x8, =607744
    str w2, [x22, x8]
    ldr x13, =0xa5a5a5a5a5a5a5a5
    stp x13, x13, [x24]
    /* The captured closure is a reference to the poll descriptor. */
    add x13, sp, #160
    str x13, [sp, #32]
    add x13, sp, #32
    str x13, [sp]
    mov x0, x19
    add x1, sp, #168
    ldr x2, [sp, #128]
    mov x3, x21
    ldr x4, [sp, #136]
    mov x5, x22
    ldr x6, [sp, #144]
    ldr x7, [sp, #152]
    mov x8, x24
    bl generate
    /* Serialize a fixed 96-byte record; OR every designated reset word. */
    ldp x8, x9, [x24]
    stp x8, x9, [sp, #368]
    ldp x8, x9, [x21]
    stp x8, x9, [sp, #384]
    ldp x8, x9, [x19, #40]
    ldr x10, [x19, #80]
    stp x8, x9, [sp, #400]
    str x10, [sp, #416]
    add x0, x19, #104
    ldr x1, =17408
    bl fold
    str w2, [sp, #424]
    mov x0, x23
    ldr x1, =229376
    bl fold
    str w2, [sp, #428]
    mov x0, x22
    ldr x1, [sp, #144]
    bl fold
    str w2, [sp, #432]
    ldr w8, [x21, #-8]
    ldr w9, [x21, #16]
    str w8, [sp, #436]
    str w9, [sp, #440]
    ldr w8, [x22, #-4]
    ldr x9, =607744
    ldr w9, [x22, x9]
    str w8, [sp, #444]
    str w9, [sp, #448]
    ldr x8, [sp, #144]
    ldr w9, [x22, x8, lsl #2]
    str w9, [sp, #452]          /* first word outside the supplied logits */
    str xzr, [sp, #456]
    add x1, sp, #368
    mov x2, #96
.Lwrite:
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le failure
    add x1, x1, x0
    subs x2, x2, x0
    b.ne .Lwrite
    subs x26, x26, #1
    b.ne .Lcase
    mov x0, #0
    b exit_
fill:
    str w2, [x0], #4
    subs x1, x1, #1
    b.ne fill
    ret
fold:
    mov w2, wzr
    cbz x1, .Ldone
.Lfold:
    ldr w3, [x0], #4
    orr w2, w2, w3
    subs x1, x1, #1
    b.ne .Lfold
.Ldone:
    ret
read_all:
    mov x0, #0
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le failure
    add x1, x1, x0
    subs x2, x2, x0
    b.ne read_all
    ret
failure:
    mov x0, #1
exit_:
    mov x8, #93
    svc #0
.ltorg
