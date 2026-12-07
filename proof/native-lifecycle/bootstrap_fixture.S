// The matching musl _start prefix from harden_fixture.S initializes this guest.
fixture_main:
    sub sp,sp,#64
    cmp w0,#2
    b.ne bad
    ldr x9,[x1,#8]
    ldrb w20,[x9]
    sub w20,w20,#48
    cmp w20,#3
    b.hi bad
    // Confirm absence of a device before running the real controller.
    mov x0,#-100
    adr x1,nsm_name
    mov x2,#0
    mov x3,#0
    mov x8,#48
    svc #0
    cmn x0,#2
    b.ne bad
    mov x0,#1
    mov x1,#47
    mov x2,#0
    mov x8,#24
    svc #0
    cmp x0,#47
    b.ne bad
    cbz w20,run
    cmp w20,#1
    b.eq emfile
    mov x0,#0
    mov x8,#57
    svc #0
    cbnz x0,bad
    sub w10,w20,#1
    b limit
emfile:
    mov w10,#3
limit:
    stp x10,x10,[sp,#16]
    mov x0,#0
    mov x1,#7
    add x2,sp,#16
    mov x3,#0
    mov x8,#261
    svc #0
    cbnz x0,bad
run:
    // Same LinuxPlatform layout as main, with a sentinel in the inactive
    // descriptor slot. A genuine failed NSM open replaces this slot with 19.
    str wzr,[sp]
    mov w21,#0x5151
    movk w21,#0x5151,lsl #16
    str w21,[sp,#4]
    mov w9,#2
    strb w9,[sp,#8]
    mov x0,sp
    bl controller
    cmp w0,#1
    b.ne bad
    ldr w9,[sp]
    cbnz w9,bad
    ldrb w9,[sp,#8]
    cmp w9,#2
    b.ne bad
    ldr w9,[sp,#4]
    cmp w20,#0
    mov w10,#19
    csel w10,w10,w21,eq
    cmp w9,w10
    b.ne bad
    mov x0,#47
    mov x1,#1
    mov x8,#25
    svc #0
    cmn x0,#9
    b.ne bad
    mov x0,#0
    b exit_guest
bad:
    mov x0,#61
exit_guest:
    mov x8,#93
    svc #0
nsm_name:
    .asciz "/dev/nsm"
