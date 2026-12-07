// Enter the actual effects::request with the Established object returned by
// the real client handshake. The existing paired fixture owns its provider boxes.
connect_return:
    mov x29, sp
    sub sp, sp, #33, lsl #12
    add x0, x29, #1, lsl #12
    add x0, x0, #0xe90              // the original StreamIo borrow
    add x1, x29, #0x620             // Established returned to its original caller
    add x2, sp, #0x40
    str xzr, [x2]                    // production request ID
    add x3, sp, #0x50
    mov w9, #65
    strb w9, [x3]
    mov x4, #1
    add x5, sp, #0xc0                // 10-byte request record
    mov x6, #10
    add x7, sp, #0xe0                // 26-byte encrypted record
    add x8, sp, #0x90                // private return
    mov x9, #26
    add x10, sp, #1, lsl #12
    stp x9, x10, [sp]
    mov x9, #0xf01a                 // 61466 encrypted response capacity
    add x10, sp, #17, lsl #12
    stp x9, x10, [sp, #16]
    mov x9, #0xf00a                 // 61450 plaintext capacity
    str x9, [sp, #32]
    ldr x16, =0x383ef8
    blr x16
    add x1, sp, #0x90
    mov x2, #24
    bl emit
    add x1, sp, #17, lsl #12
    mov x2, #10
    bl emit
    mov x0, #0
    b exit
