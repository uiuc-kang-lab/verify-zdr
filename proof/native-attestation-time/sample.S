// Public fixture input is the 4396-byte historical COSE document and one u64
// time. All five original DER slices and all linked client code remain intact.
run_case:
    sub sp, sp, #2, lsl #12
    add x19, sp, #0x400
    mov x1, x19
    mov x2, #4404
    bl fixture_read
    // Table order is root, three intermediate CAs, and the separate signing leaf.
    add x20, sp, #0x220
    add x9, x19, #1583
    mov x10, #533
    stp x9, x10, [x20]
    add x9, x19, #2119
    mov x10, #707
    stp x9, x10, [x20,#16]
    add x9, x19, #2829
    mov x10, #792
    stp x9, x10, [x20,#32]
    add x9, x19, #3624
    mov x10, #644
    stp x9, x10, [x20,#48]
    add x9, x19, #932
    mov x10, #638
    stp x9, x10, [x20,#64]
    mov x21, #0
    add x22, sp, #0x300
fixture_profile:
    add x9, x20, x21, lsl #4
    ldp x0, x1, [x9]
    mov x8, sp
    bl original_profile
    ldr x9, [sp]
    cmp x9, #2
    b.eq fixture_error
    ldp x9,x10,[sp,#0x180]
    stp x9,x10,[x22],#16
    add x21,x21,#1
    cmp x21,#5
    b.ne fixture_profile
    // Rust Vec descriptor with four borrowed CA descriptors.
    mov x9,#4
    str x9,[sp,#0x200]
    str x20,[sp,#0x208]
    str x9,[sp,#0x210]
    mov x0,#1
    movz x1,#0xdf13
    movk x1,#0x22,lsl #16
    mov x2,#533
    ldp x3,x4,[x20,#64]
    add x5,sp,#0x200
    add x9,x19,#1,lsl #12
    add x9,x9,#300
    ldr x6,[x9]
    mov x8,sp
    bl original_path
    ldr x9,[sp]
    cbz x9,fixture_rejected
    // Successful path returns the length of the validated signing point.
    ldr x10,[sp,#8]
    mov x9,#1
    b fixture_report
fixture_rejected:
    ldrb w10,[sp,#8]
fixture_report:
    stp x9,x10,[x22]
    mov x0,#1
    add x1,sp,#0x300
    mov x2,#96
    mov x8,#64
    svc #0
    cmp x0,#96
    b.ne fixture_error
    mov x0,#0
    b fixture_exit
fixture_read:
    mov x0,#0
    mov x8,#63
    svc #0
    cmp x0,#1
    b.lt fixture_error
    add x1,x1,x0
    subs x2,x2,x0
    b.ne fixture_read
    ret
fixture_error:
    mov x0,#7
fixture_exit:
    mov x8,#93
    svc #0
