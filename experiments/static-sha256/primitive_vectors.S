// Linux AArch64 test entry point. Input is a fixed 2048-byte packet.
// Header fields are operation, nonce, AD length and input length. Key begins at +32.
.global _start
.text
_start:
    sub sp,sp,#4096
    mov x19,sp
    mov x1,sp
    mov x2,#2048
read_more:
    mov x0,#0
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le fail
    add x1,x1,x0
    subs x2,x2,x0
    b.ne read_more
    ldr w9,[x19]
    cbz w9,curve
    ldr x1,[x19,#8]
    add x0,x19,#32
    add x2,x19,#64
    ldr w3,[x19,#16]
    add x4,x2,x3
    ldr w5,[x19,#20]
    add x6,x19,#2048
    mov x7,#1536
    cmp w9,#1
    b.ne decrypt
    bl aead_noise_encrypt
    mov x2,x0
    add x1,x19,#2048
    b emit
decrypt:
    add x8,x19,#3600
    bl aead_noise_decrypt
    ldrb w10,[x19,#3600]
    cbnz w10,reject
    ldr x2,[x19,#3608]
    add x1,x19,#2048
    b emit
reject:
    // Return the destination bytes as well, so the checker can observe failure behavior.
    ldr w2,[x19,#20]
    sub w2,w2,#16
    add x1,x19,#2048
    mov x8,#64
    mov x0,#1
    svc #0
    cmp x0,x2
    b.ne fail
    mov x0,#2
    b exit
curve:
    add x1,x19,#32
    add x0,x19,#64
    add x8,x19,#2048
    bl dalek_clamp
    add x1,x19,#2048
    mov x2,#32
emit:
    mov x8,#64
    mov x0,#1
    svc #0
    cmp x0,x2
    b.ne fail
    mov x0,#0
    b exit
fail:
    mov x0,#3
exit:
    mov x8,#93
    svc #0
