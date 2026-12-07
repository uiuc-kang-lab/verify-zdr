/* Normal BPE entry, with the actual capacities and nonzero prior spare words.
   Write complete result, both work arrays and all adjacent canaries. */
.text
.global _start
_start:
    sub sp, sp, #1280
    ldr x19, =0xa5a5a5a5a5a5a5a5
next:
    mov x20, sp
    mov x21, #144
read_loop:
    mov x0,#0
    mov x1,x20
    mov x2,x21
    mov x8,#63
    svc #0
    cbz x0,eof
    tbnz x0,#63,bad
    add x20,x20,x0
    subs x21,x21,x0
    b.ne read_loop
    add x20,sp,#144
    mov x21,#68
init:
    stp x19,x19,[x20],#16
    subs x21,x21,#1
    b.ne init
    ldp w1,w3,[sp]
    ldr w5,[sp,#8]
    cmp w1,#128
    b.hi bad
    cmp w3,#128
    b.hi bad
    cmp w5,#128
    b.hi bad
    add x0,sp,#16
    add x8,sp,#152
    add x2,sp,#176
    add x4,sp,#704
    bl bpe
    add x20,sp,#144
    mov x21,#1088
write_loop:
    mov x0,#1
    mov x1,x20
    mov x2,x21
    mov x8,#64
    svc #0
    cmp x0,#0
    b.le bad
    add x20,x20,x0
    subs x21,x21,x0
    b.ne write_loop
    b next
eof:
    cmp x21,#144
    b.ne bad
    mov x0,#0
    b exit
bad:
    mov x0,#2
exit:
    mov x8,#93
    svc #0
.ltorg
