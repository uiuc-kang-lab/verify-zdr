/* Exercise the original PT_LOAD segments. Input is four LE u64s specifying
   operation, token, logits length and either a model fd or decoder position. */
.text
.global _start
_start:
  sub sp,sp,#2,lsl #12
  mov x0,sp
  mov x1,#32
  bl read_all
  ldp x19,x20,[sp]
  ldp x21,x22,[sp,#16]
  cmp x19,#2
  b.eq step_error
  /* Map the full table. File-backed input uses the authenticated model fd.
     Anonymous synthetic input supplies one row at its true token offset. */
  mov x0,#0
  mov x1,#311164928
  cmp x19,#3
  b.ne map_length_ready
  movz x1,#0
  movk x1,#18190,lsl #16
map_length_ready:
  mov x2,#1
  mov x3,#2
  mov x4,x22
  cbnz x19,map_table
  mov x2,#3
  mov x3,#34
  mov x4,#-1
map_table:
  mov x5,#0
  mov x8,#222
  svc #0
  cmn x0,#4095
  b.hs failed
  mov x23,x0
  cmp x19,#3
  b.eq constructor_step
  cbnz x19,table_ready
  add x0,x23,x20,lsl #11
  mov x1,#2048
  bl read_all
table_ready:
  mov x8,#2
  mov x9,#311164928
  stp x8,x23,[sp,#32]
  str x9,[sp,#48]
  mov x24,#-1
  str x24,[sp,#56]
  add x25,sp,#1,lsl #12
  str x24,[x25,#64]
  add x0,sp,#32
  mov x1,x20
  add x2,sp,#64
  mov x3,#1024
  bl embedding
  add x1,sp,#56
  mov x2,#4112
  b write_output
constructor_step:
  /* A complete constructed Decoder, cache for one position and vocabulary-sized
     logits. The external test observes the real embedding return PC. */
  mov x0,#0x41000000
  mov x1,#0x100000
  mov x2,#3
  mov x3,#34
  mov x4,#-1
  mov x5,#0
  mov x8,#222
  svc #0
  mov x24,#0x41000000
  cmp x0,x24
  b.ne failed
  mov x0,x23
  movz x1,#0
  movk x1,#18190,lsl #16
  add x2,x24,#32,lsl #12
  mov x3,#57344
  mov x4,#1
  mov x8,x24
  bl decoder
  ldr x8,[x24]
  cmp x8,#2
  b.ne failed
.ifdef kv_cache_fixture
  /* Sparse normal-memory backing for fixtures that seed a legal later-position
     cache. The checker writes only the tested record and neighboring canaries. */
  mov x0,#0x50000000
  mov x1,#0x1c000000
  mov x2,#3
  mov x3,#34
  mov x4,#-1
  mov x5,#0
  mov x8,#222
  svc #0
  mov x9,#0x50000000
  cmp x0,x9
  b.ne failed
.endif
  mov x0,x24
  mov x1,x20
  add x2,x24,#96,lsl #12
  movz x3,#20864
  movk x3,#2,lsl #16
  bl model_step
  b failed
step_error:
  add x0,sp,#256
  str x22,[x0,#40]
  mov x9,#2
  str x9,[x0,#96]
  mov x1,x20
  mov x2,#0
  mov x3,x21
  bl model_step
  str x0,[sp,#32]
  add x1,sp,#32
  mov x2,#8
write_output:
  mov x0,#1
  mov x8,#64
  svc #0
  cmp x0,x2
  b.ne failed
  mov x0,#0
  b finish
read_all:
  mov x2,x1
  mov x1,x0
repeat_read:
  mov x0,#0
  mov x8,#63
  svc #0
  cmp x0,#0
  b.le failed
  add x1,x1,x0
  subs x2,x2,x0
  b.ne repeat_read
  ret
failed:
  mov x0,#1
finish:
  mov x8,#93
  svc #0
