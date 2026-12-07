// Ordinary calls on prefixes of the archived public Signing1 structure.
// The high four padding bytes after the Rust discriminant are never emitted.
run_case:
    sub sp, sp, #160
    mov x0, xzr
    mov x1, sp
    mov x2, #4
    mov x8, #63
    svc #0
    cmp x0, #4
    b.ne fail
    ldr w20, [sp]
    mov w9, #4309
    cmp w20, w9
    b.hi fail
    adr x19, message
    bl rust_sha384
    mov x1, x19
    mov x2, x20
    mov x8, sp
    bl rust_hash
    mov x0, #1
    mov x1, x19
    mov x2, x20
    add x8, sp, #80
    bl nitro_hash384
    mov x1, sp
    mov x2, #4
    bl emit
    add x1, sp, #8
    mov x2, #72
    bl emit
    add x1, sp, #80
    mov x2, #49
    bl emit
    mov x0, xzr
    b done
emit:
    mov x3, x2
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, x3
    b.ne fail
    ret
fail:
    mov x0, #3
done:
    mov x8, #93
    svc #0
.balign 16
message:
.incbin "message.bin"
