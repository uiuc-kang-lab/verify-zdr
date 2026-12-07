// Invoke the linked Rust constructor with Linux mappings and report its exact
// result object. X8 is the indirect result pointer in the candidate's ABI.
.text
.global _start
_start:
    sub sp, sp, #18, lsl #12
    mov x0, #0
    mov x1, sp
    mov x2, #24
    mov x8, #63
    svc #0
    cmp x0, #24
    b.ne failed
    ldp x24, x25, [sp]        // packed weight length, capacity
    ldr x26, [sp, #16]        // cache cells

    mov x0, #0
    mov w1, #1192099840
    mov x2, #1               // model backing, PROT_READ
    bl map_anonymous
    mov x27, x0
    mov x0, #0
    mov w1, #0x1000
    movk w1, #0x1c00, lsl #16 // maximum cache size plus one page
    mov x2, #3
    bl map_anonymous
    add x28, x0, #16
    mov x6, #-1
    stur x6, [x28, #-8]       // before the cache
    str x6, [x28]
    mov x23, #2048
    cmp x25, x23
    csel x23, x25, x23, ls
    cbnz x23, fixture_size
    mov x23, #1
fixture_size:
    mov x5, #57344
    mul x23, x23, x5
    lsl x23, x23, #2
    add x5, x28, x23
    stur x6, [x5, #-8]
    str x6, [x5]             // after the cache
    add x5, x28, x23, lsr #1
    str x6, [x5]

    // Seed every byte on each successful geometry. This exercises the actual
    // large memset even when the lazy anonymous mapping would read as zero.
    mov x19, #0
    mov w5, #1192099840
    cmp x24, x5
    b.ne prepare_record
    sub x5, x25, #1
    cmp x5, #2047
    b.hi prepare_record
    mov x5, #57344
    mul x5, x25, x5
    cmp x26, x5
    b.ne prepare_record
    mov x19, x23
    mov x5, x28
    mov x6, x19
    movi v0.16b, #0xa5
seed_cache:
    stp q0, q0, [x5], #32
    subs x6, x6, #32
    b.ne seed_cache

prepare_record:
    add x22, sp, #64         // output record with guard bytes on both ends
    sub x5, x22, #8
    mov w7, #0xa5a5
    movk w7, #0xa5a5, lsl #16
    orr x7, x7, x7, lsl #32
    mov w6, #8742            // 69,936 bytes including guards
fill_record:
    str x7, [x5], #8
    subs w6, w6, #1
    b.ne fill_record

    mov x0, x27
    mov x1, x24
    mov x2, x28
    mov x3, x26
    mov x4, x25
    mov x8, x22
    bl decoder

    cbz x19, report
    mov x5, x28
    mov x6, x19
check_cache:
    ldp x9, x10, [x5], #16
    orr x9, x9, x10
    cbnz x9, failed
    subs x6, x6, #16
    b.ne check_cache
report:
    // Include actual pointer identities and the sentinel cache values. The
    // response contains the complete record, including its untouched padding.
    stp x27, x28, [sp]
    add x5, x28, x23
    ldur x6, [x28, #-8]
    ldr x7, [x28]
    stp x6, x7, [sp, #16]
    add x9, x28, x23, lsr #1
    ldr x6, [x9]
    ldur x7, [x5, #-8]
    stp x6, x7, [sp, #32]
    ldr x6, [x5]
    str x6, [sp, #48]
    mov x1, sp
    mov w2, #4456           // 56-byte header + guarded record
    movk w2, #1, lsl #16
write_result:
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le failed
    add x1, x1, x0
    subs x2, x2, x0
    b.ne write_result
    mov x0, #0
    b leave
map_anonymous:
    mov x3, #0x22
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    cmp x0, #0
    b.lt failed
    ret
failed:
    mov x0, #1
leave:
    mov x8, #93
    svc #0
