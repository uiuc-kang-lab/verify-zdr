// Frame: 64-byte DH object, 64-byte primitive trait-object fields, raw secret,
// output with 16-byte sentinels on each side. Only the DH field is accessed.
.text
.global _start
_start:
    sub sp, sp, #224
    mov x19, sp
    add x20, x19, #64
    str x19, [x20, #16]
    ldr x9, =selected_vtable
    str x9, [x20, #24]
record:
    add x21, x19, #128
    mov x22, #32
read_more:
    mov x0, #0
    mov x1, x21
    mov x2, x22
    mov x8, #63
    svc #0
    tbnz x0, #63, bad
    cbz x0, eof
    add x21, x21, x0
    subs x22, x22, x0
    b.ne read_more
    movi v0.16b, #0xa5
    stp q0, q0, [x19, #160]
    stp q0, q0, [x19, #192]
    mov x0, x20
    add x1, x19, #128
    add x8, x19, #176
    bl client_public
    // Emit both sentinels, the actual return slot, and post-reset object.
    add x1, x19, #160
    bl emit64
    mov x1, x19
    bl emit64
    b record
emit64:
    mov x0, #1
    mov x2, #64
    mov x8, #64
    svc #0
    cmp x0, #64
    b.ne bad
    ret
eof:
    cmp x22, #32
    b.ne bad
    mov x0, #0
    b done
bad:
    mov x0, #1
done:
    mov x8, #93
    svc #0
