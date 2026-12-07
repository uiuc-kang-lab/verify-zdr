// Input is exactly one length octet and 32 bytes from the public checker.
run_case:
    sub sp, sp, #192
    mov x0, #0
    add x1, sp, #128
    mov x2, #33
    mov x8, #63
    svc #0
    cmp x0, #33
    b.ne fixture_error
    ldrb w9, [sp, #128]
    cmp w9, #32
    b.hi fixture_error

    // Construct the same slice-deserializer fields as the original driver
    // at 0xb14064..0xb1408c. The typed Result occupies 64 bytes at sp+64.
    mov x8, #1
    stp xzr, x8, [sp]
    add x8, sp, #129
    stp xzr, x8, [sp, #16]
    stp x9, xzr, [sp, #32]
    mov w8, #0x01010101
    str w8, [sp, #48]
    mov w8, #0x80
    strb w8, [sp, #52]
    mov x0, sp
    add x8, sp, #64
    bl nsm_deserialize

    // Publish only the serde tag and, for a decoded device error, its code.
    ldr x9, [sp, #64]
    cmn x9, #1
    b.ne decoded
    mov w10, #255
    b publish
decoded:
    mov x10, #0x8000000000000007
    cmp x9, x10
    b.ne fixture_error
    ldr w10, [sp, #72]
publish:
    strb w10, [sp, #72]
    mov x0, #1
    add x1, sp, #64
    mov x2, #9
    mov x8, #64
    svc #0
    cmp x0, #9
    b.ne fixture_error
    mov x0, #0
    b finish
fixture_error:
    mov x0, #1
finish:
    mov x8, #93
    svc #0
