// stdin starts with the service's retained response frame, then the peer's receipt.
.text
.global _start
_start:
    sub sp, sp, #17, lsl #12
    add x9, sp, #1024
    msr tpidr_el0, x9
    add x19, sp, #2048
    mov x20, #61474
load_frame:
    mov x0, #0
    mov x1, x19
    mov x2, x20
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le failed
    add x19, x19, x0
    subs x20, x20, x0
    b.ne load_frame
    str wzr, [sp, #80]
    add x9, sp, #80
    str x9, [sp, #88]
    add x0, sp, #88
    add x1, sp, #2048
    mov x2, #61474
    bl confirm
    strb w0, [sp, #32]
    mov x0, #1
    add x1, sp, #32
    mov x2, #1
    mov x8, #64
    svc #0
    cmp x0, #1
    b.ne failed
    mov x0, #0
    b exit
failed:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
