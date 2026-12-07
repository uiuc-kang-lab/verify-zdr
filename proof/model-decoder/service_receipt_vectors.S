// Enter the linked worker after successful socket receipt. Its exit stubs are
// reached only after the original compare and final conditional branch.
.text
.global _start
_start:
    b init
    b accepted
    b rejected
init:
    sub sp, sp, #0x12, lsl #12
    add x29, sp, #0x700
    add x1, sp, #0x800
    mov x2, #8
    bl read_all
    ldr x22, [sp, #0x800]
next_case:
    cbz x22, done
    add x1, sp, #0x800
    mov x2, #16
    bl read_all
    ldr x24, [sp, #0x800]
    ldr x10, [sp, #0x808]
    // The worker receives an admitted ciphertext slice in x23/x24 and a
    // receipt buffer at fp-48 with its reported length at sp+0x450.
    mov x9, #61466
    cmp x24, x9
    b.hi fail
    cmp x24, #26
    b.lo fail
    str x10, [sp, #0x450]
    sub x1, x29, #0x30
    mov x2, #32
    bl read_all
    add x23, sp, #1, lsl #12
    and x9, x24, #15
    add x23, x23, x9
    mov x1, x23
    mov x2, x24
    bl read_all
    mov x9, #0x5a5a
    str x9, [sp, #0x440]
    str x9, [sp, #0x468]
    movz x9, #0x5d78
    movk x9, #0xb0, lsl #16
    br x9

accepted:
    // The last original instruction formed the cleanup object address.
    add x9, sp, #0x570
    cmp x0, x9
    b.ne fail
    mov w10, #255
    b report
rejected:
    // w0 still holds the worker's actual protocol error.
    mov w10, w0
report:
    ldr x9, [sp, #0x440]
    ldr x11, [sp, #0x468]
    mov x12, #0x5a5a
    cmp x9, x12
    ccmp x11, x12, #0, eq
    b.ne fail
    strb w10, [sp, #0x468]
    add x1, sp, #0x448
    mov x2, #33
write_all:
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le fail
    add x1, x1, x0
    subs x2, x2, x0
    b.ne write_all
    sub x22, x22, #1
    b next_case

read_all:
    mov x0, #0
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le fail
    add x1, x1, x0
    subs x2, x2, x0
    b.ne read_all
    ret
done:
    mov x0, #0
    b exit
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
