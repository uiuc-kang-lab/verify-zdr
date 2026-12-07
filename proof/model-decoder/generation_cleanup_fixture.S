/* Snapshot one MiB before and after returning through the linked cleanup. */
.text
.global _start
_start:
    sub sp, sp, #256, lsl #12
    mov x9, sp
    msr tpidr_el0, x9
    ldr x10, =0xa5a5a5a5a5a5a5a5
    add x11, x9, #256, lsl #12
1:  str x10, [x9], #8
    cmp x9, x11
    b.ne 1b
    mov x0, #0
    mov x1, sp
    mov x2, #32
    mov x8, #63
    svc #0
    cmp x0, #32
    b.ne .Lerror
    mov x9, sp
    ldp x11, x25, [x9]           /* clear flag, output words */
    ldp x20, x12, [x9, #16]      /* logits words, buffer alignment shift */
    add x24, x9, #22, lsl #12
    add x24, x24, x12
    add x19, x9, #25, lsl #12
    add x19, x19, x12
    add x21, x9, #4, lsl #12
    add x10, x9, #175, lsl #12
    str x10, [x21, #64]
    mov x10, #57344
    str x10, [x21, #72]
    mov x10, #1
    str x10, [x21, #96]
    lsl x22, x20, #2
    lsl x26, x25, #2
    add sp, x9, #3, lsl #12
    add x23, sp, #768
    mov x10, #7
    str x10, [x23]
    mov w10, #2
    strb w10, [x23, #8]
    cbz x11, 2f
    str xzr, [x23]
    mov w10, #3
    strb w10, [x23, #8]
2:
    /* Seed the ABI save bank in the order produced by the real prologue. */
    add x13, sp, #64
    mov x10, #29
    adr x14, .Lreturned
    stp x10, x14, [x13]
    mov x10, #28
    mov x14, #27
    stp x10, x14, [x13, #16]
    mov x10, #26
    mov x14, #25
    stp x10, x14, [x13, #32]
    mov x10, #24
    mov x14, #23
    stp x10, x14, [x13, #48]
    mov x10, #22
    mov x14, #21
    stp x10, x14, [x13, #64]
    mov x10, #20
    mov x14, #19
    stp x10, x14, [x13, #80]
    bl .Lwrite_arena
    mrs x10, tpidr_el0
    ldr x11, [x10]
    cbz x11, 3f
    b generate+0x100
3:  b generate+0x110
.Lreturned:
    /* Write the postimage before touching the observed arena. */
    mov x15, x30
    bl .Lwrite_arena
    mrs x9, tpidr_el0
    stp x29, x15, [x9]
    stp x28, x27, [x9, #16]
    stp x26, x25, [x9, #32]
    stp x24, x23, [x9, #48]
    stp x22, x21, [x9, #64]
    stp x20, x19, [x9, #80]
    mov x10, sp
    sub x10, x10, x9
    str x10, [x9, #96]
    mov x1, x9
    mov x2, #104
    bl .Lwrite_all
    mov x0, #0
    b .Lexit
.Lwrite_arena:
    mrs x1, tpidr_el0
    mov x2, #1048576
.Lwrite_all:
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le .Lerror
    add x1, x1, x0
    subs x2, x2, x0
    b.ne .Lwrite_all
    ret
.Lerror:
    mov x0, #1
.Lexit:
    mov x8, #93
    svc #0

.ltorg
