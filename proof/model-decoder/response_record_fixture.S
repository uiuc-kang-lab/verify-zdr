/* Each input frame contains the completion, lengths, request ID and guarded
   response storage. The ordinary record function runs on the original image. */
.text
.global _start
_start:
    mov x8,#65536
    sub sp,sp,x8
    mov x19,sp
    add x20,sp,#128
    mov x0,x19
    mov x1,#8
    bl read_all
    ldr x21,[x19]
again:
    cbz x21,done
    mov x0,x19
    mov x1,#40
    bl read_all
    ldr x22,[x19,#16]
    mov x0,x20
    add x1,x22,#2
    bl read_all
    ldr x8,=0xb7b7b7b7b7b7b7b7
    str x8,[x19,#48]
    ldr w8,=0x00010102
    str w8,[x19,#49]
    mov w8,#1
    strb w8,[x19,#23]
    add x0,x19,#49
    add x1,x20,#1
    mov x2,x22
    add x3,x19,#23
    ldr x4,[x19,#32]
    ldp x5,x6,[x19]
    bl record
    str x0,[x19,#40]
    add x1,x19,#40
    mov x2,#16
    bl write_all
    mov x1,x20
    add x2,x22,#2
    bl write_all
    sub x21,x21,#1
    b again
done:
    mov x0,#0
    b exit
read_all:
    mov x2,x1
    mov x1,x0
read:
    mov x0,#0
    mov x8,#63
    svc #0
    cmp x0,#0
    b.le failed
    add x1,x1,x0
    subs x2,x2,x0
    b.ne read
    ret
write_all:
    mov x0,#1
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le failed
    add x1,x1,x0
    subs x2,x2,x0
    b.ne write_all
    ret
failed:
    mov x0,#1
exit:
    mov x8,#93
    svc #0
.ltorg
