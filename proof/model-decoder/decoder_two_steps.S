/* Real BF16 constructor and two consecutive Decoder::step calls on one cache.
   stdin contains the model fd and two token IDs as little-endian u64 values. */
.text
.global _start
_start:
    sub sp, sp, #64
    mov x1, sp
    mov x2, #24
.Lread:
    mov x0, #0
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le .Lerror
    add x1, x1, x0
    subs x2, x2, x0
    b.ne .Lread
    mov x0, #0
    ldr x1, =1192099840
    mov x2, #1
    mov x3, #2
    ldr x4, [sp]
    mov x5, #0
    mov x8, #222
    svc #0
    cmn x0, #4095
    b.hs .Lerror
    mov x20, x0
    mov x0, #0
    mov x1, #2097152
    mov x2, #3
    mov x3, #34
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    cmn x0, #4095
    b.hs .Lerror
    mov x19, x0
    add x23, x19, #32, lsl #12
    add x24, x19, #160, lsl #12
    mov x0, x20
    ldr x1, =1192099840
    mov x2, x23
    ldr x3, =114688
    mov x4, #2
    mov x8, x19
    bl decoder
    ldr x8, [x19]
    cmp x8, #2
    b.ne .Lerror
    mov x21, #0
.Lstep:
    mov x0, x19
    add x8, sp, #8
    ldr x1, [x8, x21, lsl #3]
    mov x2, x24
    ldr x3, =151936
    bl model_step
    cmp w0, #255
    b.ne .Lerror
    add x21, x21, #1
    bl .Lemit
    cmp x21, #2
    b.lo .Lstep
    /* A third valid token encounters the full cache. Compare the complete
       caller-owned logits and published data again after the rejection. */
    mov x0, x19
    mov x1, #0
    mov x2, x24
    ldr x3, =151936
    bl model_step
    cmp w0, #2
    b.ne .Lerror
    bl .Lemit
    mov x0, #0
    b .Lexit
.Lemit:
    mov x26, x30
    ldp x9, x10, [x19, #40]
    ldr x11, [x19, #80]
    stp x9, x10, [sp, #32]
    str x11, [sp, #48]
    add x1, sp, #32
    mov x2, #24
    bl .Lwrite
    mov x1, x23
    ldr x2, =229376
    mul x2, x21, x2
    bl .Lwrite
    mov x1, x24
    ldr x2, =607744
    bl .Lwrite
    ret x26
.Lwrite:
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le .Lerror
    add x1, x1, x0
    subs x2, x2, x0
    b.ne .Lwrite
    ret
.Lerror:
    mov x0, #1
.Lexit:
    mov x8, #93
    svc #0
.ltorg
