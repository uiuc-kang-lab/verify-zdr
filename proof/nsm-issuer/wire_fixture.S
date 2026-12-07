// The runner embeds all original PT_LOAD segments at their linked addresses.
// Give musl the candidate program-header vector for its real TLS template.
.text
.global _start
_start:
    ldr x1, [sp]
    add x2, sp, #8
    add x9, x2, x1, lsl #3
    add x9, x9, #8
1:  ldr x10, [x9], #8
    cbnz x10, 1b
2:  ldr x10, [x9]
    cbz x10, 5f
    cmp x10, #3
    b.ne 3f
    ldr x11, =0x200040
    str x11, [x9,#8]
3:  cmp x10, #5
    b.ne 4f
    mov x11, #9
    str x11, [x9,#8]
4:  add x9, x9, #16
    b 2b
5:  adr x0, run_case
    mov x3, xzr
    mov x4, xzr
    mov x5, xzr
    b libc_start
// A closed descriptor makes the real guest ioctl take its error path.
// Reset the fixture object for each public 32-byte input.
run_case:
    sub sp, sp, #128
    mov x26, #0
case_loop:
    mov x9, #-1
    str w9, [sp, #32]
    strb wzr, [sp, #36]
    add x10, sp, #64
    mov x11, #0
fill_binding:
    add w12, w26, w11
    strb w12, [x10, x11]
    add x11, x11, #1
    cmp x11, #32
    b.ne fill_binding
    add x0, sp, #32
    mov x1, x10
    add x8, sp, #96
    bl nsm_evidence
    ldrb w9, [sp, #36]
    cmp w9, #1
    b.ne unexpected_return
    add x26, x26, #1
    cmp x26, #256
    b.ne case_loop
    mov x0, #0
    b finish
unexpected_return:
    mov x0, #1
finish:
    mov x8, #93
    svc #0
