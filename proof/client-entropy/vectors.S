// Run the frozen client entrypoints with a scripted OS callback or a real
// stdin-backed read at the fallback's cached-file-descriptor boundary.
.text
.global _start
_start:
    sub sp, sp, #2048
    add x24, sp, #1024
    msr tpidr_el0, x24
    mov x1, x24
    mov x2, #65
1:  mov x0, #0
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le abort
    add x1, x1, x0
    subs x2, x2, x0
    b.ne 1b
    str xzr, [x24,#72]  // number of attempted callbacks
    str xzr, [x24,#80]  // number of supplied bytes
    add x23, x24, #128
    movi v0.16b, #201
    stp q0, q0, [x23]
    stp q0, q0, [x23,#32]
    ldrb w22, [x24]
    ldr x9, =0x60bd68  // linked GETRANDOM_FN
    cmp w22, #3
    b.eq fallback
    b.hi fresh_cache
    adr x10, os_step
    str x10, [x9]
choose_caller:
    cbz w22, direct
    cmp w22, #1
    b.ne ephemeral
    mov x0, #1
    ldr x1, =0x58ced0  // exact linked DefaultResolver vtable
    mov x8, x23
    bl challenge
    ldr x0, [x23]
    cmp x0, #0
    cset w0, ne
    add x23, x23, #16
    b report
ephemeral:
    add x0, x24, #208
    mov x9, #1
    ldr x10, =0x5f0c80  // exact linked OsRng vtable
    stp x9, x10, [x0]
    mov x8, x23
    bl secret
    ldrb w0, [x23], #1
    b report
fresh_cache:
    // Exercise the original first-use probe and libc entry before returning.
    ldr x10, [x9]
    cbnz x10, abort
    sub w22, w22, #4
    b choose_caller
fallback:
    mov x10, #-1
    str x10, [x9]
    ldr x9, =cached_fd
    str wzr, [x9]      // fd zero supplies the bytes following this header
direct:
    mov x0, #1
    mov x1, x23
    mov x2, #32
    bl osrng
    cmp w0, #255
    cset w0, eq
report:
    strb w0, [x24,#208]
    ldrb w0, [x24,#72]
    strb w0, [x24,#209]
    ldp q0, q1, [x23]
    add x1, x24, #208
    stur q0, [x1,#2]
    stur q1, [x1,#18]
    mov x0, #1
    mov x2, #34
    mov x8, #64
    svc #0
    cmp x0, #34
    b.ne abort
    mov x0, #0
    b exit
os_step:
    cbnz x2, abort
    mrs x9, tpidr_el0
    ldr x10, [x9,#72]
    cmp x10, #64
    b.hs abort
    add x10, x10, #1
    str x10, [x9,#72]
    ldrsb x10, [x9,x10]
    cmp x10, #0
    b.lt error_step
    cbz x10, zero_step
    cmp x10, x1
    b.hi zero_step
    ldr x11, [x9,#80]
    mov x12, xzr
fill_byte:
    add x13, x11, x12
    strb w13, [x0,x12]
    add x12, x12, #1
    cmp x12, x10
    b.ne fill_byte
    add x11, x11, x10
    str x11, [x9,#80]
zero_step:
    mov x0, x10
    ret
error_step:
    cmn x10, #3
    b.eq bad_return
    cmn x10, #1
    mov w11, #4
    mov w12, #5
    csel w11, w11, w12, eq
    stur w11, [x9,#-164]
    mov x0, #-1
    ret
bad_return:
    mov x0, #-2
    ret
abort:
    mov x0, #97
exit:
    mov x8, #93
    svc #0
