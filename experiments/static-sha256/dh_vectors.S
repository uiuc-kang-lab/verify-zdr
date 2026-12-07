// Each input is one operation byte followed by 64 bytes. The original ELF
// segments are also loaded at their original VAs by the shared vector builder.
.text
.global _start
_start:
    sub sp,sp,#512
    mov x19,sp
next:
    add x21,x19,#128
    mov x22,#65
read_more:
    mov x0,#0
    mov x1,x21
    mov x2,x22
    mov x8,#63
    svc #0
    tbnz x0,#63,invalid
    cbz x0,eof
    add x21,x21,x0
    subs x22,x22,x0
    b.ne read_more
    ldrb w9,[x19,#128]
    cbz w9,snow
    cmp w9,#2
    b.hi invalid
    add x10,x19,#129
    ldp q0,q1,[x10]
    ldr x10,=0x2006f0
    ldr q4,[x10]
    cmp w9,#1
    b.eq writer_gate
    b reader_gate

// Exercise the resolver's real setters, Edwards basepoint multiplication,
// peer X25519, erasure and Option layout as one linked adapter call.
snow:
    add x9,x19,#256
    ldr x10,=0xbae3e8
    stp x9,x10,[x19,#16]
    mov x0,x19
    add x1,x19,#129
    add x2,x19,#161
    add x8,x19,#320
    bl dh_adapter
    add x1,x19,#320
    mov x2,#33
    bl emit
    add x1,x19,#256
    mov x2,#64
    bl emit
    b next

// These 64-byte slices take arbitrary Q0/Q1 values. All original words,
// including the conditional branch displacement, are copied verbatim.
writer_gate:
    .incbin "write_handshake.bin",140,64
    mov w10,#1
    b gate_result
    .space 1036-140-(.-writer_gate)
    mov w10,#0
    b gate_result
reader_gate:
    .incbin "read_handshake.bin",144,64
    mov w10,#1
    b gate_result
    .space 1148-144-(.-reader_gate)
    mov w10,#0
gate_result:
    strb w10,[x19]
    mov x1,x19
    mov x2,#1
    bl emit
    b next

emit:
    mov x0,#1
    mov x8,#64
    svc #0
    cmp x0,x2
    b.ne invalid
    ret
eof:
    cmp x22,#65
    b.ne invalid
    mov x0,#0
    b exit
invalid:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
