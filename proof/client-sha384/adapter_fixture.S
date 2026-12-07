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
// Read one little-endian uint32 length and exactly that many message bytes.
// x8 is the Rust indirect result address for Option<[u8; 48]>.
run_case:
    sub sp, sp, #8192
    mov x19, sp
    mov w20, #4
    bl read_all
    ldr w22, [sp]
    mov w9, #8128
    cmp w22, w9
    b.hi bad
    add x19, sp, #64
    mov x20, x22
    bl read_all
    mov x0, #1
    add x1, sp, #64
    mov x2, x22
    add x8, sp, #8
    bl nitro_hash384
    ldrb w9, [sp, #8]
    cmp w9, #1
    b.ne bad
    mov x0, #1
    add x1, sp, #9
    mov x2, #48
    mov x8, #64
    svc #0
    cmp x0, #48
    b.ne bad
    mov x0, xzr
    mov x8, #93
    svc #0
read_all:
    cbz x20, 2f
1:  mov x0, xzr
    mov x1, x19
    mov x2, x20
    mov x8, #63
    svc #0
    cmp x0, #1
    b.lt bad
    add x19, x19, x0
    subs x20, x20, x0
    b.ne 1b
2:  ret
bad:
    mov x0, #3
    mov x8, #93
    svc #0
