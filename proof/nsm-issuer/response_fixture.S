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
// The debugger supplies a complete successful kernel response at ioctl's SVC.
run_case:
    sub sp, sp, #128
    mov w9, #-1
    str w9, [sp, #32]
    strb wzr, [sp, #36]
    stp xzr, xzr, [sp, #64]
    stp xzr, xzr, [sp, #80]
    add x0, sp, #32
    add x1, sp, #64
    add x8, sp, #96
    bl nsm_evidence
    ldrb w9, [sp, #36]
    cbnz w9, failed
    ldr x9, [sp, #112]
    mov x10, #4396
    cmp x9, x10
    b.ne failed
    mov x0, #0
    b finish
failed:
    mov x0, #1
finish:
    mov x8, #93
    svc #0
