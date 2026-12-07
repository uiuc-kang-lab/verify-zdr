// A record contains two aligned 160-byte points followed by an operation byte.
.text
.global _start
_start:
    sub sp,sp,#496
    mov x19,sp
next:
    mov x20,x19
    mov x21,#321
read_record:
    mov x0,#0
    mov x1,x20
    mov x2,x21
    mov x8,#63
    svc #0
    tbnz x0,#63,bad
    cbz x0,eof
    add x20,x20,x0
    subs x21,x21,x0
    b.ne read_record
    ldrb w9,[x19,#320]
    mov x0,x19
    add x1,x19,#160
    add x8,x19,#336
    cbnz w9,try_double
    bl edwards_add
    b emit
try_double:
    cmp w9,#1
    b.ne bad
    bl edwards_double
emit:
    add x20,x19,#336
    mov x21,#160
write_result:
    mov x0,#1
    mov x1,x20
    mov x2,x21
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le bad
    add x20,x20,x0
    subs x21,x21,x0
    b.ne write_result
    b next
eof:
    cmp x21,#321
    b.ne bad
    mov x0,#0
    b exit
bad:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
