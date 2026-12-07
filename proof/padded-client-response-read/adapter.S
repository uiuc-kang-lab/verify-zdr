// Run the original TCP reader on fd 0. Output its Boolean and the full destination.
.text
.global _start
_start:
    ldr x11, [sp]  // With any argument, exercise EBADF.
    sub sp, sp, #17, lsl #12
    add x9, sp, #1024
    msr tpidr_el0, x9
    cmp x11, #1
    csetm w11, ne
    str w11, [sp, #80]
    add x9, sp, #80
    str x9, [sp, #88]
    add x19, sp, #2048
    mov x20, #61474
    mov x9, x20
    mov w10, #165
fill:
    sub x9, x9, #1
    strb w10, [x19, x9]
    cbnz x9, fill
    add x0, sp, #88
    mov x1, x19
    mov x2, x20
    bl reader
    strb w0, [x19, #-1]
    sub x19, x19, #1
    add x20, x20, #1
emit:
    mov x0, #1
    mov x1, x19
    mov x2, x20
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le failed
    add x19, x19, x0
    subs x20, x20, x0
    b.ne emit
    mov x0, #0
    b exit
failed:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
