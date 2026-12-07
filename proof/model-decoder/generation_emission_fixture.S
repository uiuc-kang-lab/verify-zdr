/* Enter the linked caller at the selector or decoder return using a legal
   retained loop frame. The observer stops before the next external operation. */
.text
.global _start
_start:
    sub sp, sp, #4, lsl #12
    /* The minimal runner enters without musl startup. Give the real poll
       wrapper a mapped thread area and zero its cancellation fields. */
    add x13, sp, #3, lsl #12
    add x13, x13, #1024
    sub x14, x13, #0xc8
    stp xzr, xzr, [x14, #0x28]
    str xzr, [x14, #0x38]
    msr tpidr_el0, x13
    mov x0, #0
    add x1, sp, #256
    mov x2, #32
    bl read_all
    ldr x0, [sp, #280]
    add x1, sp, #256
    mov x2, #48
    bl read_all
    ldp x27, x19, [sp, #256]      /* token, already generated */
    ldp x9, x10, [sp, #272]       /* budget, capacity minus prompt length */
    ldp x11, x12, [sp, #288]      /* poll file descriptor, entry kind */
    add x29, sp, #64
    add x23, sp, #512
    add x24, sp, #1024
    add x21, sp, #3, lsl #12
    add x13, sp, #2, lsl #12
    add x13, x13, #1024
    str x13, [sp, #16]            /* saved logits pointer */
    ldr x13, =607744
    str x13, [sp, #40]            /* saved logits byte length */
    str x10, [sp, #8]
    str x9, [sp, #32]
    sub x13, x9, #1
    str x13, [sp, #24]
    sub x22, x10, #1
    mov x25, x9
    ldr x20, =151936
    ldr x28, =151643
    add x13, sp, #176
    str x13, [sp, #160]
    add x13, sp, #184
    str x13, [sp, #176]
    str w11, [sp, #184]
    ldr x13, =0xa5a5a5a5a5a5a5a5
    stp x13, x13, [x23]
    cbnz x12, after_step
    lsl x0, x27, #32
    mov x13, #0xa00
    orr x0, x0, x13
    ldr x16, =0xb0dfa0
    br x16
after_step:
    str w27, [x24, x19, lsl #2]
    mov w0, #255
    ldr x16, =0xb0e008
    br x16
read_all:
    mov x14, x0
1:  mov x0, x14
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le 2f
    add x1, x1, x0
    subs x2, x2, x0
    b.ne 1b
    ret
2:  mov x0, #1
    mov x8, #93
    svc #0
.ltorg
