// The runner maps every original PT_LOAD byte at its linked address. Point
// musl at the original, mapped PHDR table so it initializes its real PT_TLS.
.text
.global _start
_start:
    ldr x1, [sp]
    add x2, sp, #8
    add x9, x2, x1, lsl #3
    add x9, x9, #8
.Lenv:
    ldr x10, [x9], #8
    cbnz x10, .Lenv
.Laux:
    ldr x10, [x9]
    cbz x10, .Llibc
    cmp x10, #3                   // AT_PHDR
    b.ne .Lphnum
    mov x11, #0x200000
    add x11, x11, #64
    str x11, [x9,#8]
.Lphnum:
    cmp x10, #5                   // AT_PHNUM (AT_PHENT is 56 in both images)
    b.ne .Lnext
    mov x11, #9
    str x11, [x9,#8]
.Lnext:
    add x9, x9, #16
    b .Laux
.Llibc:
    adr x0, .Lmain
    mov x3, xzr
    mov x4, xzr
    mov x5, xzr
    b libc_start_main

// Header received on stdin: entry (0 public, 1 internal), source fd,
// declared length, maximum length, flags (bit 0 overwrites the test source
// after return; bit 1 installs the interruption timer), and digest[32].
.Lmain:
    sub sp, sp, #304
    mov x19, sp
    mov x20, #72
.Lheader:
    mov x0, #0
    mov x1, x19
    mov x2, x20
    mov x8, #63
    svc #0
    cmp x0, #0
    b.le .Lbad
    add x19,x19,x0
    subs x20,x20,x0
    b.ne .Lheader
    ldr x10,[sp,#32]
    tbz x10,#1,.Lload
    // Deliver SIGALRM once in the blocking read/probe I/O tests. No SA_RESTART.
    adr x10,.Lsignal
    mov x11,#0x04000000          // SA_RESTORER
    stp x10,x11,[sp,#216]
    adr x10,.Lsigreturn
    stp x10,xzr,[sp,#232]
    mov x0,#14
    add x1,sp,#216
    mov x2,xzr
    mov x3,#8
    mov x8,#134                  // rt_sigaction
    svc #0
    cbnz x0,.Lbad
    stp xzr,xzr,[sp,#248]
    mov x11,#250
    mov x12,#1000
    mul x11,x11,x12              // 250ms, once
    stp xzr,x11,[sp,#264]
    mov x0,xzr
    add x1,sp,#248
    mov x2,xzr
    mov x8,#103                  // setitimer(ITIMER_REAL)
    svc #0
    cbnz x0,.Lbad
.Lload:
    add x0, sp, #8               // &File, whose field is the source fd
    ldp x1,x2,[sp,#16]
    add x3,sp,#40
    add x8,sp,#80                // actual Rust Result, 56 bytes
    ldr x9,[sp]
    cbnz x9,.Linternal
    bl public_load
    b .Lresult
.Linternal:
    str x0,[sp,#144]             // NativeReader<&mut File>
    add x0,sp,#144
    bl internal_load
.Lresult:
    // Output fields are normalized from active variants only: sentinel,
    // error tag OR capacity, length OR supplied bound, digest, payload.
    ldr x9,[sp,#80]
    cmn x9,#1
    b.eq .Lerror
    str xzr,[sp,#160]
    str x9,[sp,#168]
    ldr x10,[sp,#96]
    str x10,[sp,#176]
    add x11,sp,#104
    ldp q0,q1,[x11]
    add x11,sp,#184
    stp q0,q1,[x11]
    ldr x10,[sp,#32]
    tbz x10,#0,.Lsend
    // Test the returned owned allocation after changing byte zero in the
    // original *test* file. Approved model descriptors are always read-only.
    mov w10,#0x5a
    strb w10,[sp,#152]
    ldr w0,[sp,#8]
    add x1,sp,#152
    mov x2,#1
    mov x3,#0
    mov x8,#68                   // pwrite64
    svc #0
    cmp x0,#1
    b.ne .Lbad
.Lsend:
    add x1,sp,#160
    mov x2,#56
    bl .Lwrite
    ldr x1,[sp,#88]
    ldr x2,[sp,#96]
    bl .Lwrite
    b .Lok
.Lerror:
    str x9,[sp,#160]
    ldrb w10,[sp,#88]
    str x10,[sp,#168]
    stp xzr,xzr,[sp,#176]
    cmp w10,#1
    b.ne .Lerrorsend
    ldp x11,x12,[sp,#96]        // TooLarge { expected, maximum }
    stp x11,x12,[sp,#176]
.Lerrorsend:
    add x1,sp,#160
    mov x2,#32
    bl .Lwrite
.Lok:
    mov x0,#0
    b .Lexit
.Lbad:
    mov x0,#65
.Lexit:
    mov x8,#93
    svc #0
.Lwrite:
    cbz x2,.Lwritten
    mov x0,#1
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le .Lbad
    add x1,x1,x0
    sub x2,x2,x0
    b .Lwrite
.Lwritten:
    ret
.Lsignal:
    ret
.Lsigreturn:
    mov x8,#139                 // rt_sigreturn
    svc #0
