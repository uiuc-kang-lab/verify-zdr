/* Probe the original binary search directly with a stream of unsigned keys. */
.text
.global _start
_start:
    sub sp,sp,#32
next:
    mov x19,sp
    mov x20,#8
read_loop:
    mov x0,#0
    mov x1,x19
    mov x2,x20
    mov x8,#63
    svc #0
    cbz x0,eof
    tbnz x0,#63,bad
    add x19,x19,x0
    subs x20,x20,x0
    b.ne read_loop
    ldp w3,w4,[sp]
    ldr x0,=0x6f0af0
    ldr x1,=2422192
    mov x2,#4
    bl pair_record
    cbnz x0,store
    mov x1,#-1
store:
    stp x0,x1,[sp,#16]
    add x19,sp,#16
    mov x20,#16
write_loop:
    mov x0,#1
    mov x1,x19
    mov x2,x20
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le bad
    add x19,x19,x0
    subs x20,x20,x0
    b.ne write_loop
    b next
eof:
    cmp x20,#8
    b.ne bad
    mov x0,#0
    b exit
bad:
    mov x0,#2
exit:
    mov x8,#93
    svc #0
.ltorg
