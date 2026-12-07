// Original musl startup prelude enters here. The public parent lives at an
// unused address hint so its own eight input bytes are reproducible on both CPUs.
run_case:
    mov x0,#0x64000000
    mov x1,#4096
    mov x2,#3
    mov x3,#0x22
    mov x4,#-1
    mov x5,#0
    mov x8,#222
    svc #0
    mov x19,#0x64000000
    cmp x0,x19
    b.ne failed
    sub sp,sp,#240
    mov x21,sp
    mov x22,#48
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
    mov x26,#0
setup_object:
    add x20,x19,#288
    str x20,[x19,#240]
    mov w9,#48
    str x9,[x19,#224]
    mov w9,#32
    str x9,[x20,#40]
    mov w9,#1
    str w9,[x20,#48]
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
    mov x3,sp
    cbz x26,have_key
    mov x3,xzr
have_key:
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
    cbnz x26,prepared
    add x19,x19,#512
    mov x26,#1
    b setup_object
prepared:
    mov x19,#0x64000000
    add x20,x19,#288
    ldp q0,q1,[sp]
    ldr q2,[sp,#32]
    add x9,x20,#52
    stp q0,q1,[x9]
    str q2,[x9,#32]
    ldr x9,=generate
    str x9,[x19,#40]
    bl fork_id
    str w0,[x19,#112]
    mov x9,#256
    str w9,[x19,#120]
    mov x9,#65536
    str x9,[x19,#128]
    mov w9,#0x7fffffff
    str x9,[x19,#176]
    mov w9,#1
    str w9,[x19,#184]
    str w9,[x19,#232]
    mov x0,x19
    add x1,sp,#48
    mov w2,#384
    mov x3,#48
    mov w4,#0xfffffffe
    mov x5,xzr
    mov x6,xzr
    mov x7,xzr
    bl get_seed
    cmp x0,#48
    b.ne failed
    ldr x21,[sp,#48]
    add x24,sp,#64
    ldp q0,q1,[x21]
    ldr q2,[x21,#32]
    stp q0,q1,[x24]
    str q2,[x24,#32]
    add x9,x20,#52
    ldp q0,q1,[x9]
    ldr q2,[x9,#32]
    stp q0,q1,[x24,#48]
    str q2,[x24,#80]
    add x0,x19,#512
    mov x1,x21
    mov x2,#48
    mov x3,xzr
    mov x4,xzr
    ldr x5,=0x305898
    mov x6,#29
    bl instantiate
    cmp w0,#1
    b.ne failed
    add x9,x20,#564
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
