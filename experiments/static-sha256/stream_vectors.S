// Each 1024-byte input is a length, padding, a 129-byte cipher state and
// padding to the in-place buffer at offset 160. Emit the whole post-state.
.global _start
.text
_start:
    sub sp,sp,#1024
next_packet:
    mov x1,sp
    mov x2,#1024
read_more:
    mov x0,#0
    mov x8,#63
    svc #0
    cbz x0,eof
    cmp x0,#0
    b.lt fail
    add x1,x1,x0
    subs x2,x2,x0
    b.ne read_more
    ldr x2,[sp]
    cmp x2,#864
    b.hi fail
    add x0,sp,#16
    add x1,sp,#160
    bl aead_stream_apply
    add x1,sp,#16
    mov x2,#1008
write_more:
    mov x0,#1
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le fail
    add x1,x1,x0
    subs x2,x2,x0
    b.ne write_more
    b next_packet
eof:
    cmp x2,#1024
    b.ne fail
    mov x0,#0
    b exit
fail:
    mov x0,#2
exit:
    mov x8,#93
    svc #0
