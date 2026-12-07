/* Inspect the complete original return register file. The guarded decoder,
   cache and logits mappings are inaccessible on the first two rejection paths
   and read-only on the context path. The runner never loads model weights. */
.text
.global _start
_start:
  sub sp,sp,#1024
  add x19,sp,#864
  mov x20,#40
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
  mov x0,#0x41000000
  mov x1,#0x200000
  mov x2,#3
  mov x3,#34
  mov x4,#-1
  mov x5,#0
  mov x8,#222
  svc #0
  mov x19,#0x41000000
  cmp x0,x19
  b.ne .Lbad
  ldr x9,[sp,#880]
  ldr x10,[sp,#888]
  str x9,[x19,#40]
  str x10,[x19,#96]
  add x9,x19,#32,lsl #12
  str x9,[x19,#64]
  mov x9,#0x1234
  str x9,[x19,#72]
  mov x0,x19
  mov x1,#0x200000
  ldr x2,[sp,#896]
  mov x8,#226
  svc #0
  cbnz x0,.Lbad
  mov x9,#0x2000000
  msr fpcr,x9
  mov x9,#1
  msr fpsr,x9
  isb
  .irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
  movi v\r\().16b,#(\r+1)
  .endr
  mov x0,x19
  ldr x1,[sp,#864]
  ldr x3,[sp,#872]
  add x2,x19,#128,lsl #12
  mov x9,sp
  str x9,[sp,#816]
  adr x9,.Lreturned
  str x9,[sp,#824]
  .irp r,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29
  mov x\r,#(0xa000+\r)
  .endr
  bl model_step
.Lreturned:
  .irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
  str x\r,[sp,#(8*\r)]
  .endr
  mov x9,sp
  str x9,[sp,#248]
  .irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
  str q\r,[sp,#(256+16*\r)]
  .endr
  mrs x10,nzcv
  mrs x11,fpcr
  mrs x12,fpsr
  str x10,[sp,#768]
  str x11,[sp,#776]
  str x12,[sp,#784]
  mov x19,sp
  mov x20,#832
.Lwrite:
  mov x0,#1
  mov x1,x19
  mov x2,x20
  mov x8,#64
  svc #0
  cmp x0,#0
  b.le .Lbad
  add x19,x19,x0
  subs x20,x20,x0
  b.ne .Lwrite
  mov x0,#0
  b .Lend
.Lbad:
  mov x0,#1
.Lend:
  mov x8,#93
  svc #0
