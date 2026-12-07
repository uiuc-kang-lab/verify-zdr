// run_case is called by the original selected musl initialization fixture.
// Input is a public 32-byte key and 16-byte big-endian V.
run_case:
    sub sp,sp,#0x300
    mov x9,sp
    mov x10,#48
1:  stp xzr,xzr,[x9],#16
    subs x10,x10,#1
    b.ne 1b
    mov x20,sp
    mov x22,#48
2:  mov x0,#0
    mov x1,x20
    mov x2,x22
    mov x8,#63
    svc #0
    cmp x0,#1
    b.lt fail
    add x20,x20,x0
    subs x22,x22,x0
    b.ne 2b
    add x19,sp,#0x100            // DRBG's algorithm-state pointer at +0xf0
    add x20,sp,#0x200            // separate CTR block state
    str x20,[x19,#0xf0]
    mov x9,#32
    str x9,[x20,#0x28]
    mov w9,#1
    str w9,[x20,#0x30]
    ldp q0,q1,[sp]
    ldr q2,[sp,#32]
    add x21,x20,#0x34
    stp q0,q1,[x21]
    str q2,[x21,#32]
    bl new_ctx
    cbz x0,fail
    str x0,[x20]
    bl aes_ecb
    mov x1,x0
    ldr x0,[x20]
    mov x2,xzr
    mov x3,x21
    mov x4,xzr
    bl enc_init
    cbz w0,fail
    bl new_ctx
    cbz x0,fail
    str x0,[x20,#8]
    bl aes_ctr
    mov x1,x0
    ldr x0,[x20,#8]
    mov x2,xzr
    mov x3,x21
    add x4,x21,#32
    bl enc_init
    cbz w0,fail
    mov x22,#2
3:  mov x0,x19
    add x1,sp,#0x40
    mov x2,#48
    mov x3,xzr
    mov x4,xzr
    bl generate
    cbz w0,fail
    // Return output plus *actual stored* K and V. Repeat with the same
    // two now-rekeyed contexts; outputs are validated independently by host.
    ldp q0,q1,[x21]
    ldr q2,[x21,#32]
    add x1,sp,#0x40
    stp q0,q1,[x1,#48]
    str q2,[x1,#80]
    mov x0,#1
    mov x2,#96
    mov x8,#64
    svc #0
    cmp x0,#96
    b.ne fail
    subs x22,x22,#1
    b.ne 3b
    ldr x0,[x20]
    bl free_ctx
    ldr x0,[x20,#8]
    bl free_ctx
    mov x0,#0
    b done
fail:
    mov x0,#1
done:
    mov x8,#93
    svc #0
