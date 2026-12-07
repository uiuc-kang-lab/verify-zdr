/* The sole native call reads a full vocabulary mapped against a guard page. */
.text
.global _start
_start:
  sub sp,sp,#400
  mov x19,sp
  mov x20,#8
  bl .Lread
  mov x0,#0x43000000
  mov x1,#0x200000
  mov x2,#0
  mov x3,#34
  mov x4,#-1
  mov x5,#0
  mov x8,#222
  svc #0
  mov x28,#0x43000000
  cmp x0,x28
  b.ne .Lbad
  add x0,x28,#1,lsl #12
  mov x1,#149
  lsl x1,x1,#12
  mov x2,#3
  mov x8,#226
  svc #0
  cbnz x0,.Lbad
  ldr x9,[sp]
  add x21,x28,#1,lsl #12
  cbz x9,.Laligned
  add x21,x21,#2560
.Laligned:
  mov x19,x21
  movz x20,#0x4600
  movk x20,#9,lsl #16
  bl .Lread
  add x0,x28,#1,lsl #12
  mov x1,#149
  lsl x1,x1,#12
  mov x2,#1
  mov x8,#226
  svc #0
  cbnz x0,.Lbad
  ldr x9,[sp]
  lsl x9,x9,#24
  msr fpcr,x9
  isb
  mov x0,x21
  movz x1,#0x5180
  movk x1,#2,lsl #16
  adr x9,.Lreturn
  str x9,[sp,#264]
  mov x9,sp
  str x9,[sp,#272]
  .irp r,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29
  mov x\r,#(0xb000+\r)
  .endr
  bl first_max
.Lreturn:
  .irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
  str x\r,[sp,#(8*\r)]
  .endr
  mov x9,sp
  str x9,[sp,#248]
  mrs x10,fpcr
  str x10,[sp,#256]
  mov x0,#1
  mov x1,sp
  mov x2,#280
  mov x8,#64
  svc #0
  cmp x0,#280
  b.ne .Lbad
  mov x0,#0
  b .Lexit
.Lread:
  mov x0,#0
  mov x1,x19
  mov x2,x20
  mov x8,#63
  svc #0
  cmp x0,#0
  b.le .Lbad
  add x19,x19,x0
  subs x20,x20,x0
  b.ne .Lread
  ret
.Lbad:
  mov x0,#1
.Lexit:
  mov x8,#93
  svc #0
