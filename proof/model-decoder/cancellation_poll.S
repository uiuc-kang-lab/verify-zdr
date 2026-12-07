// Repeatedly call the linked generation callback on the fd received from the host.
// The harness owns the input and output descriptors and the synthetic musl TLS.
.text
.global _start
_start:
    sub sp, sp, #2, lsl #12
    add x19, sp, #1, lsl #12
    add x10, x19, #200
    msr tpidr_el0, x10
    str wzr, [x19, #44]
    add x20, sp, #128
    add x10, x20, #8
    add x11, x20, #16
    stp x10, x11, [x20]
    add x1, x19, #48
    mov x2, #1
    bl input
    mov x21, #6
next:
    add x1, x20, #16
    mov x2, #4
    bl input
    mov x0, x20
    ldr x16, =poll_cancel
    blr x16
    strb w0, [x20, #24]
    mov x0, #1
    add x1, x20, #24
    mov x2, #1
    mov x8, #64
    svc #0
    cmp x0, #1
    b.ne failed
    subs x21, x21, #1
    b.ne next
    mov x0, #0
    b exit
input:
    mov x0, #0
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le failed
    add x1, x1, x0
    subs x2, x2, x0
    b.ne input
    ret
failed:
    mov x0, #77
exit:
    mov x8, #93
    svc #0
