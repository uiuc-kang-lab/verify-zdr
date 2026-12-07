// The fixture calls only Nsm::open in the original static image. Restore its
// program headers before real musl startup, as in the other issuer fixtures.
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
run_case:
    bl nsm_open
    cmp x0, #37
    b.eq accepted
    mov x9, #19
    movk x9, #2, lsl #32
    cmp x0, x9
    b.ne unexpected
    mov w0, #1
    b finish
accepted:
    mov w0, #0
    b finish
unexpected:
    mov w0, #2
finish:
    mov x8, #93
    svc #0
