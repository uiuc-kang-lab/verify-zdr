// The selected provider method and its digest state occupy disjoint stack
// regions. The user's input is a short pipe packet.
.text
.global _start
_start:
    sub sp, sp, #2048
    add x19, sp, #640
    mov x0, xzr
    mov x1, x19
    mov x2, #520
    mov x8, #63
    svc #0
    cmp x0, #8
    b.lt fail
    ldp w22, w23, [x19], #8
    sub x0, x0, #8
    cmp x0, x22
    b.ne fail
    ldr x9, =0x609528
    str w23, [x9]
    add x20, sp, #320
    mov x0, x20
    bl native_init
    cmp x0, #1
    b.ne fail
    cbz x22, empty
    add x10, sp, #96
    str x10, [sp, #8]
    str xzr, [sp, #24]
    str xzr, [sp, #40]
    str x20, [sp, #56]
    mov x9, #1
    str x9, [x10, #112]
    ldr x9, =native_update
    str x9, [x10, #144]
    mov x0, sp
    b update
empty:
    mov x0, xzr
update:
    mov x1, x19
    mov x2, x22
    bl evp_update
    cmp x0, #1
    b.ne fail
    add x0, sp, #544
    mov x1, x20
    bl native_final
    cmp x0, #1
    b.ne fail
    mov x0, #1
    add x1, sp, #544
    mov x2, #48
    mov x8, #64
    svc #0
    cmp x0, #48
    cset w0, ne
    b exit
fail:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
