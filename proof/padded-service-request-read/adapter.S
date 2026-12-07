// Run the linked VSOCK Read implementation and io_step on a local socket FD.
// The standalone guest provides TLS for the ordinary libc wrappers.
.text
.global _start
_start:
    sub sp, sp, #5, lsl #12
    add x24, sp, #1024
    msr tpidr_el0, x24
    // Read the fixture mode from descriptor 0, where the harness supplies a socket.
    mov x0, #0
    mov x1, sp
    mov x2, #1
    mov x8, #63
    svc #0
    cmp x0, #1
    b.ne failed
    ldrb w19, [sp]
    cbz w19, read_fd
    cmp w19, #4
    b.eq read_fd
    cmp w19, #5
    b.eq read_fd
    cmp w19, #1
    b.eq errno_step
    cmp w19, #2
    b.eq errno_step
    cmp w19, #3
    b.ne failed
    // Exercise the linked frame writer, including its network-order header.
    str wzr, [sp,#16]
    add x4, sp,#16
    str x4, [sp,#24]
    add x0, sp,#24
    adr x1, payload
    mov x2, #11
    mov x3, #11
    bl writer
    b report
errno_step:
    // Native nix Errno values EINTR=4 and EIO=5. The real converter registers
    // the linked OS error table and io_step receives the resulting Rust Error.
    add w0, w19, #3
    bl convert
    mov x1,x0
    mov x0,#1
    bl io_step
    b report
read_fd:
    str wzr, [sp,#16]
    add x0,sp,#16
    add x1,sp,#2048
    mov x2,#16425
    bl vs_read
    bl io_step
    cmp w19,#5
    b.ne report
    cbnz x0,failed
    cmp x1,#11
    b.ne failed
    add x0,sp,#16
    add x1,sp,#2059
    mov x2,#16414
    bl vs_read
    bl io_step
report:
    str w0,[sp,#32]
    str w1,[sp,#36]
    mov x0,#1
    add x1,sp,#32
    mov x2,#8
    mov x8,#64
    svc #0
    mov x0,#0
    b exit
failed:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
payload:
    .ascii "public data"
