/* A normal call into the authenticated ELF. Input is FPCR, 1024 little-endian
   binary32 words, then 1024 BF16 weights. Return both canaries and FPCR. */
.text
.global _start
_start:
  sub sp,sp,#4,lsl #12
  mov x19,sp
  mov x20,#6152
read_input:
  mov x0,#0
  mov x1,x19
  mov x2,x20
  mov x8,#63
  svc #0
  cmp x0,#0
  b.le failed
  add x19,x19,x0
  subs x20,x20,x0
  b.ne read_input
  ldr x0,[sp]
  msr fpcr,x0
  isb
  add x0,sp,#8
  mov x1,#1024
  add x2,sp,#2,lsl #12
  mov x8,#2
  add x9,x0,#1,lsl #12
  mov x10,#2048
  stp x8,x9,[x2]
  str x10,[x2,#16]
  add x3,x2,#128
  mov x4,#1024
  mov x19,#-1
  stur x19,[x3,#-8]
  add x20,x3,#1,lsl #12
  str x19,[x20]
  bl norm
  mrs x8,fpcr
  str x8,[x20,#8]
  add x19,sp,#2,lsl #12
  add x19,x19,#120
  mov x20,#4120
write_result:
  mov x0,#1
  mov x1,x19
  mov x2,x20
  mov x8,#64
  svc #0
  cmp x0,#0
  b.le failed
  add x19,x19,x0
  subs x20,x20,x0
  b.ne write_result
  mov x0,#0
  b finish
failed:
  mov x0,#1
finish:
  mov x8,#93
  svc #0
