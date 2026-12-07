// Ordinary calls to the linked bit count and recoder for the same public BIGNUM.
// Input words and spare limbs are supplied explicitly by the fixture.
run_case:
    sub sp, sp, #1280
records:
    add x19, sp, #32
    mov x20, #12
    bl read_all
    ldp w10, w11, [sp, #32]
    cmn w10, #1
    b.eq done
    cmp w10, #6
    b.hi fail
    cmp w10, w11
    b.hi fail
    cmp w11, #128
    b.hi fail
    ldr w23, [sp, #40]
    cbz w23, fail
    cmp w23, #4
    b.hi fail
    add x19, sp, #128
    cmp w11, #0
    csel x9, xzr, x19, eq
    str x9, [sp]
    stp w10, w11, [sp, #8]
    str wzr, [sp, #16]
    lsl w20, w11, #3
    bl read_all
    mov w24, wzr
flags:
    str w24, [sp, #20]
    mov x0, sp
    bl count_bits
    str w0, [sp, #48]
    mov x0, sp
    mov w1, w23
    add x2, sp, #56
    bl recode
    cbz x0, fail
    mov x22, x0
    ldr x9, [sp, #56]
    cbz x9, fail
    cmp x9, #385
    b.hi fail
    add x19, sp, #48
    mov x20, #4
    bl emit
    add x19, sp, #56
    mov x20, #8
    bl emit
    mov x19, x22
    ldr x20, [sp, #56]
    bl emit
    mov x0, x22
    mov x1, xzr
    mov x2, xzr
    bl release_array
    cbnz w24, records
    mov w24, #4
    b flags
read_all:
    cbz x20, returned
    mov x0, xzr
    mov x8, #63
    b raw_io
emit:
    mov x0, #1
    mov x8, #64
raw_io:
    mov x1, x19
    mov x2, x20
    svc #0
    cmp x0, #1
    b.lt fail
    add x19, x19, x0
    subs x20, x20, x0
    b.eq returned
    cmp x8, #63
    b.eq read_all
    b emit
returned:
    ret
done:
    mov x0, xzr
    b finish
fail:
    mov x0, #3
finish:
    mov x8, #93
    svc #0
