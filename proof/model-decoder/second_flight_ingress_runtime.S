// Complete the selected client's test fixture with normal musl TLS and boxed
// provider storage, so a rejected handshake can run the real Rust destructors.
// On process entry the Linux stack holds argc, argv, envp and the auxiliary vector.
    ldr x0, [sp]
    add x9, sp, #8
    ldr x1, [x9]
    add x0, x9, x0, lsl #3
    add x0, x0, #8
    ldr x16, =0x55fa1c              // __init_libc(envp, argv[0])
    blr x16
