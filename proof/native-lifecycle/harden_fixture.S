// Standalone guest entry in the original PT_LOAD mapping. Initialize musl TLS
// with the original program headers before invoking the linked harden routine.
.text
.global _start
_start:
    ldr x1,[sp]
    add x2,sp,#8
    add x9,x2,x1,lsl #3
    add x9,x9,#8
1:  ldr x10,[x9],#8
    cbnz x10,1b
2:  ldr x10,[x9]
    cbz x10,4f
    cmp x10,#3
    b.ne 3f
    mov x11,#0x200000
    add x11,x11,#64
    str x11,[x9,#8]
3:  cmp x10,#5
    b.ne 5f
    mov x11,#9
    str x11,[x9,#8]
5:  add x9,x9,#16
    b 2b
4:  adr x0,fixture_main
    mov x3,xzr
    mov x4,xzr
    mov x5,xzr
    b libc_start_main

fixture_main:
    sub sp,sp,#256
    cmp w0,#2
    b.ne bad
    ldr x9,[x1,#8]
    ldrb w20,[x9]
    cmp w20,#97
    b.ne 6f
    mov w20,#58
6:  sub w20,w20,#48
    cmp w20,#10
    b.hi bad
    // Mark SIGCHLD ignored with SA_NOCLDWAIT. No child is created or signalled.
    mov x10,#1
    mov x11,#2
    stp x10,x11,[sp]
    stp xzr,xzr,[sp,#16]
    mov x0,#17
    mov x1,sp
    mov x2,#0
    mov x3,#8
    mov x8,#134
    svc #0
    cbnz x0,bad
    // Place inherited, potentially public descriptor copies at 47 and 48.
    mov x0,#1
    mov x1,#47
    mov x2,#0
    mov x8,#24
    svc #0
    cmp x0,#47
    b.ne bad
    mov x0,#2
    mov x1,#48
    mov x2,#0
    mov x8,#24
    svc #0
    cmp x0,#48
    b.ne bad
    cmp w20,#8
    b.lo configure
    b.eq open_failure
    // Null opens as descriptor zero. Target 1 or 2 is outside RLIMIT_NOFILE.
    mov x0,#0
    mov x8,#57
    svc #0
    cbnz x0,bad
    sub w10,w20,#8
    b set_limit
open_failure:
    // Force EMFILE after close_range in this isolated guest.
    mov x10,#3
set_limit:
    stp x10,x10,[sp]
    mov x0,#0
    mov x1,#7
    mov x2,sp
    mov x3,#0
    mov x8,#261
    svc #0
    cbnz x0,bad
    b call
configure:
    mov x19,#0
close_low:
    lsrv x9,x20,x19
    tbz x9,#0,next
    mov x0,x19
    mov x8,#57
    svc #0
    cbnz x0,bad
next:
    add x19,x19,#1
    cmp x19,#3
    b.ne close_low
call:
    bl harden
    cmp w20,#8
    b.lo accepted
    cbnz w0,bad
    cmp w20,#8
    b.eq done
    // The completed prefix now names null. The failed target still names its
    // original pipe, establishing the actual open-versus-dup failure boundary.
    mov x19,#0
    sub w21,w20,#8
failed_prefix:
    mov x0,x19
    mov x1,sp
    mov x8,#80
    svc #0
    cbnz x0,bad
    ldr w10,[sp,#16]
    and w10,w10,#0xf000
    cmp x19,x21
    b.eq failed_pipe
    cmp w10,#2,lsl #12
    b.ne bad
    ldr x10,[sp,#32]
    cmp x10,#0x103
    b.ne bad
    add x19,x19,#1
    b failed_prefix
failed_pipe:
    cmp w10,#1,lsl #12
    b.ne bad
    b done
accepted:
    cmp w0,#1
    b.ne bad
    // Check the actual kernel-visible hard/soft core limits and dumpable state.
    mov x0,#0
    mov x1,#4
    mov x2,#0
    mov x3,sp
    mov x8,#261
    svc #0
    cbnz x0,bad
    ldp x10,x11,[sp]
    orr x10,x10,x11
    cbnz x10,bad
    mov x0,#3
    mov x1,#0
    mov x2,#0
    mov x3,#0
    mov x4,#0
    mov x8,#167
    svc #0
    cbnz x0,bad
    mov x0,#17
    mov x1,#0
    mov x2,sp
    mov x3,#8
    mov x8,#134
    svc #0
    cbnz x0,bad
    ldp x10,x11,[sp]
    cbnz x10,bad
    tbnz x11,#1,bad
    // Check Linux /dev/null (character device major 1, minor 3) in all slots.
    mov x19,#0
low_slots:
    mov x0,x19
    mov x1,sp
    mov x8,#80
    svc #0
    cbnz x0,bad
    ldr w10,[sp,#16]
    and w10,w10,#0xf000
    cmp w10,#2,lsl #12
    b.ne bad
    ldr x10,[sp,#32]
    cmp x10,#0x103
    b.ne bad
    add x19,x19,#1
    cmp x19,#3
    b.ne low_slots
    // Both intentionally inherited high descriptors must now produce EBADF.
    mov x19,#47
high_slots:
    mov x0,x19
    mov x1,#1
    mov x8,#25
    svc #0
    cmn x0,#9
    b.ne bad
    add x19,x19,#1
    cmp x19,#49
    b.ne high_slots
    mov x0,#0
    mov x1,sp
    mov x2,#1
    mov x8,#63
    svc #0
    cbnz x0,bad
    mov x19,#1
no_output:
    mov x0,x19
    mov x1,sp
    mov x2,#1
    mov x8,#64
    svc #0
    cmp x0,#1
    b.ne bad
    add x19,x19,#1
    cmp x19,#3
    b.ne no_output
done:
    mov x0,#0
    b exit_guest
bad:
    mov x0,#63
exit_guest:
    mov x8,#93
    svc #0
