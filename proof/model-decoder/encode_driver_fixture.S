/* Repeated valid UTF-8 slices. All three calls target original executable
   bytes; a second normalization buffer lets the host compare live payloads. */
.text
.global _start
_start:
    sub sp,sp,#1536
    add x19,sp,#256
next:
    mov x9,sp
    mov x10,#224
read_record:
    mov x0,#0
    mov x1,x9
    mov x2,x10
    mov x8,#63
    svc #0
    cmp x0,#0
    b.lt bad
    b.eq eof
    add x9,x9,x0
    subs x10,x10,x0
    b.ne read_record
    mov x9,x19
    mov x10,#80
    ldr x11,=0xa5a5a5a5a5a5a5a5
1:  stp x11,x11,[x9],#16
    subs x10,x10,#1
    b.ne 1b
    mov x0,sp
    ldr x1,[sp,#192]
    add x2,x19,#528
    ldr x3,[sp,#208]
    add x4,x19,#48
    ldr x5,[sp,#216]
    mov x8,x19
    bl normalize
    ldr x1,[sp,#192]
    mov x0,#0
    cbz x1,no_piece
    mov x0,sp
    bl piece_len
no_piece:
    str x0,[x19,#16]
    add x9,x19,#512
    mov x10,#34
    ldr x11,=0xa5a5a5a5a5a5a5a5
2:  stp x11,x11,[x9],#16
    subs x10,x10,#1
    b.ne 2b
    mov x0,sp
    ldr x1,[sp,#192]
    add x2,x19,#256
    ldr x3,[sp,#200]
    add x4,x19,#528
    ldr x5,[sp,#208]
    add x6,x19,#1056
    ldr x7,[sp,#216]
    add x8,x19,#24
    bl token_encode
    mov x9,x19
    mov x10,#1280
write_record:
    mov x0,#1
    mov x1,x9
    mov x2,x10
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le bad
    add x9,x9,x0
    subs x10,x10,x0
    b.ne write_record
    b next
eof:
    cmp x10,#224
    b.ne bad
    mov x0,#0
    b exit
bad:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
.ltorg
