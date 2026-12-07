// The runner embeds all original PT_LOAD segments at their linked addresses.
// Give musl the candidate program-header vector for its real TLS template.
.text
.global _start
_start:
    ldr x1, [sp]
    add x2, sp, #8
    add x9, x2, x1, lsl #3
    add x9, x9, #8
1:  ldr x10, [x9], #8
    cbnz x10, 1b
2:  ldr x10, [x9]
    cbz x10, 5f
    cmp x10, #3
    b.ne 3f
    ldr x11, =0x200040
    str x11, [x9,#8]
3:  cmp x10, #5
    b.ne 4f
    mov x11, #9
    str x11, [x9,#8]
4:  add x9, x9, #16
    b 2b
5:  adr x0, run_case
    mov x3, xzr
    mov x4, xzr
    mov x5, xzr
    b libc_start
// Input is an exact 97-byte uncompressed point, 48-byte digest and 96-byte r||s.
// Return the actual Rust bool from NativeVerifier::verify_signature as the exit status.
run_case:
    sub sp, sp, #256
    mov x19, sp
    mov x20, #241
1:  mov x0, #0
    mov x1, x19
    mov x2, x20
    mov x8, #63
    svc #0
    cmp x0,#1
    b.lt bad_input
    add x19,x19,x0
    subs x20,x20,x0
    b.ne 1b
    mov x0, #1
    mov x1, sp
    mov x2, #97
    add x3, sp, #97
    add x4, sp, #145
    mov x5, #96
    bl verify_sig
    mov x8, #93
    svc #0
bad_input:
    mov x0, #3
    mov x8,#93
    svc #0
