/* Enter the real selector with an initialized arbitrary-index generation frame. */
.text
.global _start
_start:
    sub sp, sp, #160, lsl #12
    mov x0, #0
    add x1, sp, #256
    mov x2, #32
    mov x8, #63
    svc #0
    cmp x0, #32
    b.ne .Lerror
    ldr x16, [sp, #264]
    and x19, x16, #2047
    ubfx x17, x16, #11, #18
    add x29, sp, #64
    add x23, sp, #512
    add x24, sp, #1024
    add x21, sp, #3, lsl #12
    add x11, sp, #4, lsl #12
    mov x25, #2048
    lsl x26, x25, #2
    ldr x20, =151936
    mov x22, #2046
    ldr x28, =151643
    ldr x10, =0xa5a5a5a5a5a5a5a5
    mov x12, sp
    add x13, sp, #168
1:  str x10, [x12], #8
    cmp x12, x13
    b.ne 1b
    mov x12, #2047
    str x12, [sp, #8]
    str x11, [sp, #16]
    str x19, [sp, #24]
    add x12, x19, #1
    str x12, [sp, #32]
    ldr x12, =607744
    str x12, [sp, #40]
    stp x10, x10, [x23]
    mov x12, x24
    add x13, x24, x26
2:  str x10, [x12], #8
    cmp x12, x13
    b.ne 2b
    mov x12, x11
    add x13, x11, x20, lsl #2
3:  stp xzr, xzr, [x12], #16
    cmp x12, x13
    b.ne 3b
    mov w12, #0x3f800000
    tbz x16, #31, 4f
    ldr w12, =0x7fc12345
4:  str w12, [x11, x17, lsl #2]
    mov x9, #0xbad
    b generate+0x280
.Lerror:
    mov x8, #93
    mov x0, #1
    svc #0
.ltorg
