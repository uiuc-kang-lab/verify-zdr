.global _start
.text
_start:
    b run
    b observe
    b extract_input
    b expanded_keys
    b empty
observe:
    // At either gate exit, emit the public key, transcript and saved RFC value.
    mov x0, #1
    mov x1, sp
    mov x2, #96
    mov x8, #64
    svc #0
    // Emit the returned Option and the gate outcome supplied by the probe.
    strb w11, [sp, #193]
    mov x0, #1
    add x1, sp, #160
    mov x2, #34
    mov x8, #64
    svc #0
    mov x0, #1
    add x1, sp, #1424
    mov x2, #64
    mov x8, #64
    svc #0
    mov x0, #0
    b exit
extract_input:
    add x10, sp, #224
    cmp x0, x10
    b.ne fail
    add x10, sp, #912
    cmp x1, x10
    b.ne fail
    add x10, sp, #1040
    cmp x2, x10
    b.ne fail
    add x10, sp, #64
    cmp x3, x10
    b.ne fail
    cmp x4, #32
    b.ne fail
    ldr x10, =write_handshake+228
    cmp x30, x10
    b.ne fail
    mov x12, x3
    mov x1, x2
    bl write32
    mov x1, x12
    bl write32
    b empty
expanded_keys:
    add x1, sp, #224
    bl write32
    add x1, sp, #256
    bl write32
    add x1, sp, #128
    bl write32
    add x1, sp, #32
    bl write32
empty:
    mov x0, #0
    b exit
write32:
    mov x0, #1
    mov x2, #32
    mov x8, #64
    svc #0
    ret
run:
    sub sp, sp, #2, lsl #12
    mov x0, #0
    add x1, sp, #1536
    mov x2, #128
    mov x8, #63
    svc #0
    cmp x0, #128
    b.ne fail
    add x0, sp, #512
    add x1, sp, #640
    add x2, sp, #1536
    add x3, sp, #832
    add x4, sp, #896
    add x10, sp, #1024
    str x10, [x0, #16]
    movz x10, #0xe3e8
    movk x10, #0xba, lsl #16
    str x10, [x0, #24]
    add x10, sp, #1152
    str x10, [x0, #32]
    ldp q0, q1, [x2, #32]
    stp q0, q1, [x1, #32]
    ldp q0, q1, [x2, #64]
    stp q0, q1, [x3]
    ldp q0, q1, [x2, #96]
    stp q0, q1, [x1]
    add x10, sp, #1728
    str x10, [x0, #40]
    movz x11, #0xe4f8
    movk x11, #0xba, lsl #16
    str x11, [x0, #48]
    movi v0.16b, #0xa5
    stp q0, q0, [x4]
    str q0, [x4, #32]
    movi v0.16b, #0xcf
    stp q0, q0, [x10]
    bl write_handshake
    strb w0, [sp, #1800]
    mov x0, #1
    add x1, sp, #1800
    mov x2, #1
    mov x8, #64
    svc #0
    mov x0, #1
    add x1, sp, #896
    mov x2, #48
    mov x8, #64
    svc #0
    mov x0, #1
    add x1, sp, #640
    mov x2, #64
    mov x8, #64
    svc #0
    add x1, sp, #1728
    bl write32
    mov x0, #1
    add x1, sp, #1024
    mov x2, #64
    mov x8, #64
    svc #0
    b empty
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
