/* Fixed 24 columns, two rows. Input: u64 FPCR, 24 FP32 words and 48 BF16s. */
.text
.global _start
_start:
  sub sp,sp,#512
  mov x19,sp
  mov x20,#200
read_loop:
  mov x0,#0
  mov x1,x19
  mov x2,x20
  mov x8,#63
  svc #0
  cmp x0,#0
  b.le failed
  add x19,x19,x0
  subs x20,x20,x0
  b.ne read_loop
  ldr x8,[sp]
  msr fpcr,x8
  isb
  add x0,sp,#208
  add x1,sp,#8
  mov x2,#24
  add x3,sp,#256
  mov x4,#2
  mov x8,#2
  add x9,sp,#104
  mov x10,#96
  stp x8,x9,[x0]
  str x10,[x0,#16]
  mov x11,#-1
  stur x11,[x3,#-8]
  str x11,[x3,#8]
  bl matvec
  mrs x11,fpcr
  str x11,[sp,#272]
  mov x0,#1
  add x1,sp,#248
  mov x2,#32
  mov x8,#64
  svc #0
  cmp x0,#32
  b.ne failed
  mov x0,#0
  b finish
failed:
  mov x0,#1
finish:
  mov x8,#93
  svc #0
