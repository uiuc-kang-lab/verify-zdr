/* Each record has a u64 byte count plus a valid UTF-8 slice. Alternate
   starting at the left or ending at the right guard page. The input is
   read-only during the entire native call. */
.text
.global _start
_start:
    sub sp,sp,#32
    mov x0,#0
    mov x1,#0x22
    lsl x1,x1,#12
    mov x2,#0
    mov x3,#34
    mov x4,#-1
    mov x5,#0
    mov x8,#222
    svc #0
    cmp x0,#0
    b.lt bad
    add x19,x0,#0x1000
    mov x20,#0
record:
    mov x9,sp
    mov x10,#8
    bl read_all
    ldr x21,[sp]
    cbz x21,exit_ok
    cmp x21,#0x20000
    b.hi bad
    mov x2,#3
    bl protect
    add x22,x19,#0x20000
    sub x22,x22,x21
    tst x20,#1
    csel x22,x22,x19,ne
    mov x9,x22
    mov x10,x21
    bl read_all
    mov x2,#1
    bl protect
    mov x0,x22
    mov x1,x21
    bl piece_len
    str x0,[sp,#16]
    mov x9,#8
    add x10,sp,#16
output:
    mov x0,#1
    mov x1,x10
    mov x2,x9
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le bad
    add x10,x10,x0
    subs x9,x9,x0
    b.ne output
    add x20,x20,#1
    b record
protect:
    mov x0,x19
    mov x1,#0x20000
    mov x8,#226
    svc #0
    cbnz x0,bad
    ret
read_all:
    mov x0,#0
    mov x1,x9
    mov x2,x10
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le bad
    add x9,x9,x0
    subs x10,x10,x0
    b.ne read_all
    ret
exit_ok:
    mov x0,#0
    b exit
bad:
    mov x0,#2
exit:
    mov x8,#93
    svc #0
.ltorg
