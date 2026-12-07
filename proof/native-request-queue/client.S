// The inherited fixture returns here with the established session and live TCP stream.
// Read a public test prompt and call the selected client's ordinary encoder and request wrapper.
connect_return:
    mov x29, sp
    sub sp, sp, #5, lsl #12
    add x1, sp, #64
    mov x2, #8
    bl fixture_read
    ldr x20, [sp, #64]
    cmp x20, #4, lsl #12
    b.hi fail
    add x1, sp, #256
    mov x2, x20
    bl fixture_read
    add x0, sp, #256
    mov x1, x20
    mov x2, #1
    add x8, sp, #96
    ldr x16, =0x38ed68          // protocol::encode_request(prompt, 1)
    blr x16
    ldr x9, [sp, #96]
    cmn x9, #1
    b.eq fail
    add x0, sp, #144           // Result<Response, io::Error>
    add x1, x29, #1, lsl #12
    ldr x1, [x1, #0xe90]       // the same TcpStream used for both handshake flights
    add x2, x29, #0x620        // live Established returned by the original client
    ldp x3, x4, [sp, #104]     // encoded body pointer and length
    ldr x16, =0x389ff4          // protocol::request(&mut stream, session, body)
    blr x16
    ldr x9, [sp, #144]
    cmn x9, #1
    b.eq fail
    // Retain only the successful return in the public fixture result.
    mov x9, #1
    strb w9, [sp, #192]
    add x1, sp, #192
    mov x2, #1
    bl emit
    mov x0, #0
    b exit
fixture_read:
    cbz x2, fixture_read_done
    mov x0, #0
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le fail
    add x1, x1, x0
    subs x2, x2, x0
    b.ne fixture_read
fixture_read_done:
    ret
