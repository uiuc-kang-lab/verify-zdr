/* Three inherited socket descriptors exercise a live peer, EBADF and EPIPE.
   The linked frame writer owns all socket I/O. stdout carries only its returns. */
.text
.global _start
_start:
    sub sp,sp,#0x12,lsl #12
    add x9,sp,#0x11,lsl #12
    msr tpidr_el0,x9
    mov x19,sp
    add x20,sp,#128
    mov x1,x19
    mov x2,#8
    bl read_all
    ldr x21,[x19]
again:
    cbz x21,done
    mov x1,x19
    mov x2,#24
    bl read_all
    ldp x22,x23,[x19,#8]
    cbz x22,call
    mov x1,x20
    mov x2,x22
    bl read_all
call:
    mov x0,x19
    mov x1,x20
    mov x2,x22
    mov x3,x23
    bl frame
    str w0,[x19,#32]
    mov x0,#1
    add x1,x19,#32
    mov x2,#4
    mov x8,#64
    svc #0
    cmp x0,#4
    b.ne fail
    sub x21,x21,#1
    b again
done:
    mov x0,#0
    b exit
read_all:
    mov x0,#0
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le fail
    add x1,x1,x0
    subs x2,x2,x0
    b.ne read_all
    ret
fail:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
