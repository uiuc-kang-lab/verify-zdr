// Appended to the verified original musl initialization prelude.
// Layout: child 0..287, state 288..463, input 464..540, output 544..687.
run_case:
    sub sp,sp,#688
    mov x19,sp
    add x20,sp,#288
    add x21,sp,#464
    add x24,sp,#544
    mov x22,#77
read_input:
    mov x0,#0
    mov x1,x21
    mov x2,x22
    mov x8,#63
    svc #0
    cmp x0,#1
    b.lt failed
    add x21,x21,x0
    subs x22,x22,x0
    b.ne read_input
    mov x9,sp
    mov x10,#29
clear_structs:
    stp xzr,xzr,[x9],#16
    subs x10,x10,#1
    b.ne clear_structs
    str x20,[x19,#240]
    mov w9,#48
    str x9,[x19,#224]
    mov w9,#32
    str x9,[x20,#40]
    mov w9,#1
    str w9,[x20,#48]
    movi v0.16b,#0xa5
    add x10,x20,#52
    stp q0,q0,[x10]
    str q0,[x10,#32]
    mov x22,#0
setup_context:
    bl new_evp
    cbz x0,failed
    mov x23,x0
    str x23,[x20,x22,lsl #3]
    cmp x22,#1
    b.eq ctr_method
    bl aes_ecb
    b have_method
ctr_method:
    bl aes_ctr
have_method:
    mov x1,x0
    mov x0,x23
    mov x2,xzr
    mov x3,xzr
    cmp x22,#2
    b.ne config
    adr x3,fixed_df_key
config:
    mov x4,xzr
    mov x5,#1
    bl evp_init
    cmp w0,#1
    b.ne failed
    add x22,x22,#1
    cmp x22,#3
    b.ne setup_context
    mov x0,x19
    add x1,sp,#464
    mov x2,#48
    mov x3,xzr
    mov x4,xzr
    add x5,x1,#48
    mov x6,#29
    bl instantiate
    cmp w0,#1
    b.ne failed
    add x9,x20,#52
    ldp q0,q1,[x9]
    ldr q2,[x9,#32]
    stp q0,q1,[x24]
    str q2,[x24,#32]
    mov x0,x19
    add x1,x24,#48
    mov x2,#48
    mov x3,xzr
    mov x4,xzr
    bl generate
    cmp w0,#1
    b.ne failed
    add x9,x20,#52
    ldp q0,q1,[x9]
    ldr q2,[x9,#32]
    stp q0,q1,[x24,#96]
    str q2,[x24,#128]
    mov x0,#1
    mov x1,x24
    mov x2,#144
    mov x8,#64
    svc #0
    cmp x0,#144
    b.ne failed
    mov x0,#0
    b finish
failed:
    mov x0,#65
finish:
    mov x8,#93
    svc #0
fixed_df_key:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
