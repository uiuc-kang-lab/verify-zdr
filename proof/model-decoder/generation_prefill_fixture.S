/* Enter the genuine generate symbol with a mapped decoder reset record and
   independent writable prompt/output/logits buffers. */
.text
.global _start
_start:
    sub sp, sp, #512
    mov x19, sp
    mov x20, #32
    mov x22, #0
    bl read_all
    ldr x22, [sp, #24]
    mov x19, sp
    mov x20, #48
    bl read_all
    mov x0, #0x41000000
    mov x1, #0x400000
    mov x2, #3
    mov x3, #34
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    mov x26, #0x41000000
    cmp x0, x26
    b.ne bad
    ldr x9, [sp]                /* capacity */
    str x9, [x26, #96]
    add x10, x26, #0x100, lsl #12
    str x10, [x26, #64]
    mov x11, #57344
    mul x12, x9, x11
    str x12, [x26, #72]
    mov w13, #-1
    str w13, [x10]
    add x10, x10, x12, lsl #2
    stur w13, [x10, #-4]
    str w13, [x26, #104]
    str w13, [x26, #80]
    add x10, x26, #0x11, lsl #12
    str w13, [x10, #100]       /* last activation */
    add x19, x26, #0x20, lsl #12
    ldr x20, [sp, #8]
    lsl x20, x20, #2
    cbz x20, prompt_done
    bl read_all
prompt_done:
    add x10, x26, #0x24, lsl #12
    ldr x0, [sp,#16]
    bl seed
    add x10, x26, #0x40, lsl #12
    ldr x0, [sp,#24]
    bl seed
    add x8, x26, #0x26, lsl #12
    ldr x13, =0xa5a5a5a5a5a5a5a5
    stp x13, x13, [x8]
    /* musl ppoll uses thread cancellation and error fields. */
    add x10, x26, #0xf0, lsl #12
    msr tpidr_el0, x10
    add x11, x26, #0x28, lsl #12
    add x12, x11, #16
    str x12, [x11]
    ldr x13, [sp,#40]
    str w13, [x12]
    mov x0, x26
    add x1, x26, #0x20, lsl #12
    ldr x2, [sp,#8]
    add x3, x26, #0x24, lsl #12
    ldr x4, [sp,#16]
    add x5, x26, #0x40, lsl #12
    ldr x6, [sp,#24]
    ldr x7, [sp,#32]
    str x11, [sp]              /* ninth argument */
    bl generate
    mov x0, #0
    b exit
seed:
    mov w11, #0xabac
    stur w11, [x10,#-4]
    cbz x0, marker
    mov w12, #-1
    str w12, [x10]
    add x10, x10, x0, lsl #2
    stur w12, [x10,#-4]
marker:
    str w11, [x10]
    ret
read_all:
    mov x0, x22
    mov x1, x19
    mov x2, x20
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le bad
    add x19, x19, x0
    subs x20, x20, x0
    b.ne read_all
    ret
bad:
    mov x0, #2
exit:
    mov x8, #93
    svc #0
.ltorg
