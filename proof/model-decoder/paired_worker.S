// Start with a model descriptor, connected stream, responder secrets and an
// already approved public key/binding. First-flight and application bytes
// arrive exclusively over that stream. Keep the actual worker's frame layout.
.text
.global _start
_start:
    b begin
    b accepted
    b mismatch
    b worker_error
begin:
    ldr x0,[sp]
    add x9,sp,#8
    ldr x1,[x9]
    add x0,x9,x0,lsl #3
    add x0,x0,#8
    ldr x16,=0xb861e8             // service __init_libc(envp,argv[0])
    blr x16
    sub sp,sp,#5,lsl #12
    add x1,sp,#0xb00
    mov x2,#152
    bl read_input
    ldr x4,[sp,#0xb00]
    // Pinned encrypted-chat fixture maps and constructs the real model here.
    /* MODEL_AND_PRODUCER */
    add x9,x26,#0x400,lsl #12
    ldr w10,[sp,#0xb90]          // supplied cancellation descriptor
    str w10,[x9]
    str x9,[x25,#96]             // cancellation probe argument in Producer
    add x9,x26,#0x410,lsl #12
    stp x26,x9,[sp,#0x30]       // handler and ciphertext reader allocation
    add x9,sp,#0xb08
    str x9,[sp,#0x138]          // worker's single borrowed socket
    add x21,x26,#0x420,lsl #12   // private request, plain and sealed response
    add x22,x26,#0x430,lsl #12
    add x23,x26,#0x450,lsl #12
    add x29,sp,#0x820

    add x0,sp,#0xd00             // responder provider storage
    add x10,x0,#480
    adr x11,fill_random
    str x11,[x10,#24]
    add x9,sp,#0xb70             // responder's 32-byte ephemeral seed
    stp x9,x10,[x0,#8]
    add x9,x0,#128
    ldr x10,=0xbae3e8
    stp x9,x10,[x0,#24]
    add x9,x0,#224
    str x9,[x0,#40]
    add x9,x0,#352
    ldr x10,=0xbae4f8
    stp x9,x10,[x0,#48]
    add x1,sp,#0xb10             // static private, public, handshake binding
    add x2,sp,#0xb30
    add x3,sp,#0xb50
    add x8,sp,#0x588             // live Started at 0x570, inner at +24
    str xzr,[sp,#0x570]          // empty fixture-owned evidence allocation
    mov w9,#16392
    mov w10,#61440
    stp w9,w10,[x29,#-64]        // Started policy limits at +0x270
    bl build_responder
    ldrb w9,[sp,#0x718]          // Started + 424
    cmp w9,#1
    b.ne failed
    add x0,sp,#0x448
    ldr x1,[sp,#0x138]
    add x2,sp,#0x3e0
    mov x3,#48
    mov x4,#48
    bl checked_read
    ldrb w9,[sp,#0x448]
    cbnz w9,failed
    ldr x25,[sp,#0x450]
    cmp x25,#48
    b.ne failed
    b worker+0x49c               // 0xb05c14, original finish call through verdict
accepted:
    mov w0,#255
    b report
mismatch:
    // w0 is the worker's own receipt mismatch return code.
    b report
worker_error:
    mov w0,w19                  // error saved by worker before cleanup
report:
    strb w0,[sp,#0xb00]
    mov x0,#1
    add x1,sp,#0xb00
    mov x2,#1
    mov x8,#64
    svc #0
    cmp x0,#1
    b.ne failed
    mov x0,#0
    b exit
fill_random:
    cmp x2,#32
    b.ne failed
    ldp q0,q1,[x0]
    stp q0,q1,[x1]
    mov w0,#255
    ret
read_input:
    mov x0,#0
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le failed
    add x1,x1,x0
    subs x2,x2,x0
    b.ne read_input
    ret
failed:
    mov x0,#77
exit:
    mov x8,#93
    svc #0
.ltorg
