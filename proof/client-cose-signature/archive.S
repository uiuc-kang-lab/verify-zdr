// The common launcher above this entry starts the pinned image's own libc.
// The only input is the hash-pinned public AWS sample embedded at link time.
run_case:
    sub sp, sp, #320
    adr x19, document
    mov x0, x19
    mov w1, #4396
    mov x8, sp
    bl cose_decode
    ldr x9, [sp]
    cbz x9, fail

    // The public DER offsets are specific to the immutable AWS sample.
    // Vec<&[u8]>: capacity, pointer to four contiguous slice pairs, length.
    mov w9, #4
    add x10, sp, #80
    stp x9, x10, [sp, #48]
    str x9, [sp, #64]
    add x9, x19, #1583
    mov w10, #533
    stp x9, x10, [sp, #80]
    add x9, x19, #2119
    mov w10, #707
    stp x9, x10, [sp, #96]
    add x9, x19, #2829
    mov w10, #792
    stp x9, x10, [sp, #112]
    add x9, x19, #3624
    mov w10, #644
    stp x9, x10, [sp, #128]
    mov x0, #1
    ldr x1, =0x22df13
    mov w2, #533
    add x3, x19, #932
    mov w4, #638
    add x5, sp, #48
    ldr x6, =1680004560
    add x8, sp, #144
    bl path_verify
    ldp x20, x21, [sp, #144]
    cmp x21, #97
    b.ne fail
    cbz x20, fail

    ldp x0, x1, [sp]
    ldp x2, x3, [sp, #16]
    add x8, sp, #160
    bl signature_structure
    ldr x9, [sp, #160]
    cmn x9, #1
    b.eq fail
    ldp x22, x23, [sp, #168]
    mov x0, #1
    mov x1, x22
    mov x2, x23
    add x8, sp, #192
    bl hash384
    ldrb w9, [sp, #192]
    cmp w9, #1
    b.ne fail

    mov x0, #1
    mov x1, x20
    mov x2, x21
    add x3, sp, #193
    ldp x4, x5, [sp, #32]
    bl verify_signature
    cbz w0, fail
    // Emit only the public point, signed message, digest and signature for comparison.
    mov x1, x20
    mov x2, x21
    bl emit_public
    mov x1, x22
    mov x2, x23
    bl emit_public
    add x1, sp, #193
    mov x2, #48
    bl emit_public
    ldp x1, x2, [sp, #32]
    bl emit_public
    mov x0, #0
    b finish
emit_public:
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, #1
    b.lt fail
    add x1, x1, x0
    subs x2, x2, x0
    b.ne emit_public
    ret
fail:
    mov x0, #3
finish:
    mov x8, #93
    svc #0
.balign 4
document:
.incbin "aws.bin"
