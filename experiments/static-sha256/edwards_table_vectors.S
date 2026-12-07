#ifdef CHECK_EDWARDS_SCALAR
#define INPUT_BYTES 192
#define OUTPUT_BYTES 160
#define FRAME_BYTES 352
#else
#define INPUT_BYTES 160
#define OUTPUT_BYTES 1280
#define FRAME_BYTES 1440
#endif

.text
.global _start
_start:
    sub sp,sp,#FRAME_BYTES
    mov x19,sp
next:
    mov x20,x19
    mov x21,#INPUT_BYTES
more:
    mov x0,#0
    mov x1,x20
    mov x2,x21
    mov x8,#63
    svc #0
    tbnz x0,#63,fail
    cbz x0,eof
    add x20,x20,x0
    subs x21,x21,x0
    b.ne more
    mov x0,x19
    add x8,x19,#INPUT_BYTES
#ifdef CHECK_EDWARDS_SCALAR
    add x1,x19,#160
    bl edwards_scalar_mul
#else
    bl edwards_table
#endif
    add x20,x19,#INPUT_BYTES
    mov x21,#OUTPUT_BYTES
write_result:
    mov x0,#1
    mov x1,x20
    mov x2,x21
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le fail
    add x20,x20,x0
    subs x21,x21,x0
    b.ne write_result
    b next
eof:
    cmp x21,#INPUT_BYTES
    b.ne fail
    mov x0,#0
    b exit
fail:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
