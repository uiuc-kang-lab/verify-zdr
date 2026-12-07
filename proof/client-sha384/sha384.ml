(* OpenSSL SHA384_Init and SHA384_Final in the ARM64/musl Nitro client. *)
needs "arm/proofs/base.ml";;

let client_sha384_init_mc = define_assert_word_list "client_sha384_init_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CLIENT_SHA384_INIT")))
  [0xb0ffed29; 0xaa0003e8; 0xa9047c1f; 0x3dc27d20; 0xb0ffed29;
   0x3dc26121; 0xb0ffed29; 0x3dc10d22; 0xb0ffed29; 0xad000400;
   0x3dc06920; 0xb0ffee89; 0xad010002; 0xfd46b520; 0x52800020;
   0xfd006900; 0xd65f03c0];;
let CLIENT_SHA384_INIT_EXEC = ARM_MK_EXEC_RULE client_sha384_init_mc;;

let client_sha384_final_mc = define_assert_word_list "client_sha384_final_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CLIENT_SHA384_FINAL")))
  [0x17ffff54];;
let CLIENT_SHA384_FINAL_EXEC = ARM_MK_EXEC_RULE client_sha384_final_mc;;

let CLIENT_SHA384_FINAL_DELEGATE = prove
 (`!pc out ctx lr. pc = 0x45d274 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_sha384_final_mc /\ read PC s = word pc /\
         read X0 s = out /\ read X1 s = ctx /\ read X30 s = lr)
    (\s. read PC s = word 0x45cfc4 /\ read X0 s = out /\ read X1 s = ctx /\ read X30 s = lr)
    (MAYCHANGE [PC] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ARM_SIM_TAC CLIENT_SHA384_FINAL_EXEC [1] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV));;

(* Each 128-bit load packs two consecutive little-endian SHA-384 IV words.
   The 128-byte block buffer (offsets 80..207) lies outside both write ranges. *)
let CLIENT_SHA384_INIT = prove
 (`!pc ctx lr.
    pc = 0x45cf3c /\ nonoverlapping (ctx,216) (word pc,68) /\
    nonoverlapping (ctx,216) (word 0x2019f0,16) /\
    nonoverlapping (ctx,216) (word 0x201980,16) /\
    nonoverlapping (ctx,216) (word 0x201430,16) /\
    nonoverlapping (ctx,216) (word 0x2011a0,16) /\
    nonoverlapping (ctx,216) (word 0x22dd68,8)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_sha384_init_mc /\ read PC s = word pc /\
           read X0 s = ctx /\ read X30 s = lr /\
           read (memory :> bytes128(word 0x2019f0)) s = word 0x629a292a367cd507cbbb9d5dc1059ed8 /\
           read (memory :> bytes128(word 0x201980)) s = word 0x152fecd8f70e59399159015a3070dd17 /\
           read (memory :> bytes128(word 0x201430)) s = word 0x8eb44a876858151167332667ffc00b31 /\
           read (memory :> bytes128(word 0x2011a0)) s = word 0x47b5481dbefa4fa4db0c2e0d64f98fa7 /\
           read (memory :> bytes64(word 0x22dd68)) s = word 0x3000000000)
      (\s. read PC s = lr /\ read X0 s = word 1 /\
           read (memory :> bytes128 ctx) s = word 0x629a292a367cd507cbbb9d5dc1059ed8 /\
           read (memory :> bytes128(word_add ctx (word 16))) s = word 0x152fecd8f70e59399159015a3070dd17 /\
           read (memory :> bytes128(word_add ctx (word 32))) s = word 0x8eb44a876858151167332667ffc00b31 /\
           read (memory :> bytes128(word_add ctx (word 48))) s = word 0x47b5481dbefa4fa4db0c2e0d64f98fa7 /\
           read (memory :> bytes64(word_add ctx (word 64))) s = word 0 /\
           read (memory :> bytes64(word_add ctx (word 72))) s = word 0 /\
           read (memory :> bytes64(word_add ctx (word 208))) s = word 0x3000000000)
      (MAYCHANGE [PC;X0;X8;X9] ,, MAYCHANGE [Q0;Q1;Q2] ,,
       MAYCHANGE [memory :> bytes(ctx,80); memory :> bytes(word_add ctx (word 208),8)] ,,
       MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  let concrete_page n =
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_comb(lhs(concl th)) && rator(lhs(concl th)) = `read X9`
      then ASSUME_TAC(CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
        (REWRITE_RULE[n] th))
      else failwith "expected ADRP result") in
  FIRST_X_ASSUM(fun pc_eq ->
    if lhs (concl pc_eq) <> `pc:num` then failwith "expected address" else
    ARM_STEPS_TAC CLIENT_SHA384_INIT_EXEC [1] THEN concrete_page pc_eq THEN
    ARM_STEPS_TAC CLIENT_SHA384_INIT_EXEC (2--5) THEN concrete_page pc_eq THEN
    ARM_STEPS_TAC CLIENT_SHA384_INIT_EXEC (6--7) THEN concrete_page pc_eq THEN
    ARM_STEPS_TAC CLIENT_SHA384_INIT_EXEC (8--9) THEN concrete_page pc_eq THEN
    ARM_STEPS_TAC CLIENT_SHA384_INIT_EXEC (10--12) THEN concrete_page pc_eq THEN
    ARM_STEPS_TAC CLIENT_SHA384_INIT_EXEC (13--17)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let client_sha512_final_mc = define_word_list "client_sha512_final_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CLIENT_SHA512_FINAL")));;
let CLIENT_SHA512_FINAL_EXEC = ARM_MK_EXEC_RULE client_sha512_final_mc;;

(* SHA512_Final immediately after its final compression call, with md_len = 48. *)
let CLIENT_SHA384_OUTPUT = prove
 (`!pc ctx out sp lr a b c d e f.
    ~(val out = 0) /\ aligned 16 sp /\
    nonoverlapping (out,48) (word pc,688) /\
    nonoverlapping (out,48) (ctx,216) /\ nonoverlapping (out,48) (sp,48)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_sha512_final_mc /\ read PC s = word(pc+144) /\
           read X19 s = out /\ read X20 s = ctx /\ read SP s = sp /\
           read (memory :> bytes64(word_add sp (word 8))) s = lr /\
           read (memory :> bytes32(word_add ctx (word 212))) s = word 48 /\
           read (memory :> bytes64 ctx) s = a /\
           read (memory :> bytes64(word_add ctx (word 8))) s = b /\
           read (memory :> bytes64(word_add ctx (word 16))) s = c /\
           read (memory :> bytes64(word_add ctx (word 24))) s = d /\
           read (memory :> bytes64(word_add ctx (word 32))) s = e /\
           read (memory :> bytes64(word_add ctx (word 40))) s = f)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\ read X0 s = word 1 /\
           read (memory :> bytes64 out) s = word_bytereverse a /\
           read (memory :> bytes64(word_add out (word 8))) s = word_bytereverse b /\
           read (memory :> bytes64(word_add out (word 16))) s = word_bytereverse c /\
           read (memory :> bytes64(word_add out (word 24))) s = word_bytereverse d /\
           read (memory :> bytes64(word_add out (word 32))) s = word_bytereverse e /\
           read (memory :> bytes64(word_add out (word 40))) s = word_bytereverse f)
      (MAYCHANGE [PC;SP;X0;X8;X9;X10;X11;X19;X20;X21;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(out,48)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC(SOME_FLAGS::(!simulation_precanon_thms)) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CLIENT_SHA512_FINAL_EXEC (1--46) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[READ_MEMORY_BYTESIZED_UNSPLIT; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

(* The final block's 128-bit length trailer preserves both counter words and
   writes the high word first, in big-endian byte order, before compression. *)
let CLIENT_SHA384_LENGTH_CALL = prove
 (`!pc ctx hi lo.
    pc = 0x45cfc4 /\ nonoverlapping (ctx,216) (word pc,688)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_sha512_final_mc /\ read PC s = word(pc+112) /\
           read X20 s = ctx /\ read X21 s = word_add ctx (word 80) /\
           read (memory :> bytes64(word_add ctx (word 64))) s = lo /\
           read (memory :> bytes64(word_add ctx (word 72))) s = hi)
      (\s. read PC s = word 0x45d480 /\ read X30 s = word(pc+144) /\
           read X0 s = ctx /\ read X1 s = word_add ctx (word 80) /\ read X2 s = word 1 /\
           read (memory :> bytes64(word_add ctx (word 192))) s = word_bytereverse hi /\
           read (memory :> bytes64(word_add ctx (word 200))) s = word_bytereverse lo)
      (MAYCHANGE [PC;X0;X1;X2;X8;X9;X30] ,,
       MAYCHANGE [memory :> bytes(word_add ctx (word 192),16)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> ASSUME_TAC (CONJUNCT2 h) THEN
    ARM_SIM_TAC CLIENT_SHA512_FINAL_EXEC (1--8) THEN
    REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let client_sha512_dispatch_mc = define_assert_word_list "client_sha512_dispatch_mc"
  (term_of_bytes (Bytes.sub (load_file (Sys.getenv "ZDR_CLIENT_SHA512_DISPATCH")) 0 16))
  [0x90000d70; 0xb9452a10; 0x721a021f; 0x540071a1];;
let CLIENT_SHA512_DISPATCH_EXEC = ARM_MK_EXEC_RULE client_sha512_dispatch_mc;;

(* Both branches of the actual OpenSSL ARMV8_SHA512 feature-bit decision. *)
let CLIENT_SHA512_BLOCK_DISPATCH = prove
 (`!pc ctx block count lr caps.
    pc = 0x45d480 ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_sha512_dispatch_mc /\ read PC s = word pc /\
           read X0 s = ctx /\ read X1 s = block /\ read X2 s = count /\ read X30 s = lr /\
           read (memory :> bytes32(word 0x609528)) s = caps)
      (\s. read PC s = word(if bit 6 caps then 0x45e2c0 else 0x45d490) /\
           read X0 s = ctx /\ read X1 s = block /\ read X2 s = count /\ read X30 s = lr)
      (MAYCHANGE [PC;X16] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun pc_eq ->
    REWRITE_TAC(SOME_FLAGS::(!simulation_precanon_thms)) THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC CLIENT_SHA512_DISPATCH_EXEC [1] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_comb(lhs(concl th)) && rator(lhs(concl th)) = `read X16`
      then ASSUME_TAC(CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
        (REWRITE_RULE[pc_eq] th))
      else failwith "expected capability page") THEN
    ARM_STEPS_TAC CLIENT_SHA512_DISPATCH_EXEC (2--4) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[pc_eq] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[VAL_EQ_0; BITBLAST_RULE
      `word_and (word_zx(word_zx caps:int64):int32) (word 64) = word 0 <=> ~bit 6 (caps:int32)`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
