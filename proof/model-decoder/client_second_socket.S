// The shared selected-client fixture has populated an ordinary Ready object at
// SP+0xb80; the client's approved public key, binding and entropy are external inputs.
    add x9, x26, #4096
    msr tpidr_el0, x9              // synthetic musl TLS for the socket syscalls
    add x22, x26, #112
    add x9, x26, #96
    str x9, [x22]                   // StreamIo borrows the supplied socket
    add x25, sp, #0x7e0
    str xzr, [x25]                  // fixture's offer arrays own no allocations
    str xzr, [x25, #24]
    mov x20, #16392
    mov x21, #61440
    add x19, sp, #1, lsl #12
    add x19, x19, #0x800
    adr x9, connect_return
    str x9, [sp, #0x1188]
    b client_ready_call
connect_return:
    sub x1, sp, #0x1e0
    add x1, x1, #0x800             // original SP+0x1800 after connect RET
    mov x2, #304
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, #304
    b.ne fail
    mov x0, #0
    b exit
