// One public 52-byte input contains little-endian width and big-endian magnitude.
run_case:
    sub sp, sp, #96
read_record:
    mov x19, sp
    mov x20, #4
    bl read_all
    ldr w23, [sp]
    cbz w23, finished
    add x19, sp, #4
    mov x20, #48
    bl read_all
    add x0, sp, #4
    mov x1, #48
    mov x2, xzr
    bl scalar_import
    cbz x0, fail
    mov x21, x0
    mov w1, w23
    add x2, sp, #56
    bl signed_digits
    cbz x0, fail
    mov x22, x0
    ldr x20, [sp, #56]
    cmp x20, #385
    b.hi fail
    cbz x20, fail
    add x19, sp, #56
    mov x20, #8
    bl write_all
    mov x19, x22
    ldr x20, [sp, #56]
    bl write_all
    mov x0, x22
    mov x1, xzr
    mov x2, xzr
    bl release_array
    mov x0, x21
    bl release_scalar
    b read_record
read_all:
    mov x0, xzr
    mov x8, #63
    b io
write_all:
    mov x0, #1
    mov x8, #64
io:
    mov x1, x19
    mov x2, x20
    svc #0
    cmp x0, #1
    b.lt fail
    add x19, x19, x0
    subs x20, x20, x0
    b.eq io_done
    cmp x8, #63
    b.eq read_all
    b write_all
io_done:
    ret
fail:
    mov x0, #3
    b done
finished:
    mov x0, xzr
done:
    mov x8, #93
    svc #0
