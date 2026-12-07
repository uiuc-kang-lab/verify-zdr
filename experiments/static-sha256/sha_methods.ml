(* Specialized SHA-256 method code selected from the recorded service ELF. *)
needs "arm/proofs/base.ml";;

let sha_input_mc = define_assert_word_list "sha_input_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_INPUT_BIN")))
  [
    0xa9bd7bfd; 0xa90157f6; 0xa9024ff4; 0x910003fd; 0x3941a015; 0x52800808;
    0xaa0003f3; 0x9100a009; 0xcb150108; 0xeb080054; 0x54000142; 0x8b150120;
    0xaa0203f4; 0x94012aa7; 0x8b150294; 0x3901a274; 0xa9424ff4; 0xa94157f6;
    0xa8c37bfd; 0xd65f03c0; 0x340001d5; 0x8b150120; 0xaa0803e2; 0x8b080036;
    0x94012a9c; 0xf9401268; 0x9100a261; 0xaa1303e0; 0x52800022; 0x91000508;
    0xf9001268; 0x9400142c; 0xaa1403e2; 0xaa1603e1; 0xd346fc48; 0x927ae056;
    0x92401454; 0xb4000128; 0xf9401269; 0xaa1303e0; 0xaa0803e2; 0xaa0103f5;
    0x8b080129; 0xf9001269; 0x9400141f; 0xaa1503e1; 0x9100a260; 0x8b160021;
    0xaa1403e2; 0x94012a83; 0x3901a274; 0xa9424ff4; 0xa94157f6; 0xa8c37bfd;
    0xd65f03c0;
  ];;

let sha_result_mc = define_assert_word_list "sha_result_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_RESULT_BIN")))
  [
    0xd10403ff; 0xa90c7bfd; 0xf9006bf7; 0xa90e57f6; 0xa90f4ff4; 0x910303fd;
    0xf9401008; 0x3941a017; 0x9100a009; 0xaa0203f4; 0xaa0103f3; 0xaa0003f5;
    0xd377d908; 0x7100feff; 0xaa170d0a; 0x8b170128; 0x52801009; 0x39000109;
    0xdac00d56; 0x54000100; 0x91000500; 0xd24016e2; 0x2a1f03e1; 0x94012ac1;
    0xd27d0ae8; 0xf1001d1f; 0x54000188; 0x9100a2a1; 0xaa1503e0; 0x52800022;
    0xd10103b7; 0x940013ec; 0x6f00e400; 0xa9035aff; 0xd10103a1; 0xad0082e0;
    0x3c9c03a0; 0x14000003; 0x9100a2a1; 0xf90032b6; 0xaa1503e0; 0x52800022;
    0x940013e1; 0x90ffb608; 0x91346108; 0xf1007e9f; 0xad400d02; 0xf90012bf;
    0xad4002a1; 0x3901a2bf; 0xad000ea2; 0x54000849; 0x6e200821; 0x6e200800;
    0xd0ffb5e8; 0x3dc18102; 0x4e040423; 0x4e0c0424; 0x4e140425; 0x4e1c0421;
    0x4e0c0406; 0x4e140407; 0x4e1c0410; 0x4e040400; 0x6ea24484; 0x6ea24463;
    0x6ea244a5; 0x6ea24421; 0x6ea244c6; 0x6ea24400; 0x6ea24610; 0x6ea244e2;
    0x4e441863; 0x4e4118a1; 0x4e501842; 0x4e461800; 0x4e011861; 0x4e021800;
    0xad000261; 0x381c03bf; 0x381bc3bf; 0x381b83bf; 0x381b43bf; 0x381b03bf;
    0x381ac3bf; 0x381a83bf; 0x381a43bf; 0x390183ff; 0x390173ff; 0x390163ff;
    0x390153ff; 0x390143ff; 0x390133ff; 0x390123ff; 0x390113ff; 0x390103ff;
    0x3900f3ff; 0x3900e3ff; 0x3900d3ff; 0x3900c3ff; 0x3900b3ff; 0x3900a3ff;
    0x390093ff; 0x390083ff; 0x390073ff; 0x390063ff; 0x390053ff; 0x390043ff;
    0x390033ff; 0x390023ff; 0x390013ff; 0xa94f4ff4; 0xf9406bf7; 0xa94e57f6;
    0xa94c7bfd; 0x910403ff; 0xd65f03c0; 0xd503201f; 0x1035cc83; 0xaa1f03e0;
    0x52800401; 0xaa1403e2; 0x94014a3e;
  ];;

let sha_method_segments = ref [];;
let sha_method_slice name mc offset length =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:(byte list)->num` mc) in
  let _,code,exec = mk_sublist_of_mc name mc
    (mk_small_numeral offset,mk_small_numeral length) size in
  sha_method_segments := (name,(mc,code,offset)) :: !sha_method_segments; exec;;

let sha_method_loaded name =
  let mc,code,offset = assoc name !sha_method_segments in
  REWRITE_RULE[ADD_CLAUSES] (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE mc code offset);;

let SHA_RESULT_GUARD_EXEC =
  sha_method_slice "sha_result_guard" sha_result_mc 172 36;;

(* On return from the final compression, the adapter's exact output size of
 * 32 selects the normal path. The state counter and cursor are reset. *)
let SHA_RESULT_32_SKIPS_PANIC = prove
 (`!pc obj.
    pc = 0xb428fc /\ nonoverlapping (obj,105) (word pc,36)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) sha_result_guard /\ read PC s = word pc /\
           read X21 s = obj /\ read X20 s = word 32 /\
           read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
           read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f)
      (\s. read PC s = word(pc + 36) /\
           read (memory :> bytes128 obj) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
           read (memory :> bytes128(word_add obj (word 16))) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
           read (memory :> bytes64(word_add obj (word 32))) s = word 0 /\
           read (memory :> bytes8(word_add obj (word 104))) s = word 0)
      (MAYCHANGE [PC; X8] ,, MAYCHANGE [Q0; Q1; Q2; Q3] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(obj,105)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun pre ->
    ASSUME_TAC(CONJUNCT2 pre) THEN REWRITE_TAC(SOME_FLAGS::(!simulation_precanon_thms)) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC SHA_RESULT_GUARD_EXEC (1--2) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_comb(lhs(concl th)) && rator(lhs(concl th)) = `read X8`
      then ASSUME_TAC(CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
                       (REWRITE_RULE[CONJUNCT1 pre] th))
      else failwith "expected IV address") THEN
    ARM_STEPS_TAC SHA_RESULT_GUARD_EXEC (3--9) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[]));;

let SHA_RESULT_RETURN_EXEC =
  sha_method_slice "sha_result_return" sha_result_mc 208 260;;

(* The normal branch executes the vector serialization, writes the caller's
 * 32-byte output, touches only its own scratch below the saved registers,
 * restores the callee-saved registers, and returns to the saved address. *)
let SHA_RESULT_NORMAL_RETURN = prove
 (`!pc sp out fp lr r19 r20 r21 r22 r23.
    aligned 16 sp /\ nonoverlapping (out,32) (sp,256) /\
    ALLPAIRS nonoverlapping [(sp,129);(out,32)] [(word pc,260)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_result_return /\ read PC s = word pc /\
          read SP s = sp /\ read X29 s = word_add sp (word 192) /\ read X19 s = out /\
          read (memory :> bytes64(word_add sp (word 192))) s = fp /\
          read (memory :> bytes64(word_add sp (word 200))) s = lr /\
          read (memory :> bytes64(word_add sp (word 208))) s = r23 /\
          read (memory :> bytes64(word_add sp (word 224))) s = r22 /\
          read (memory :> bytes64(word_add sp (word 232))) s = r21 /\
          read (memory :> bytes64(word_add sp (word 240))) s = r20 /\
          read (memory :> bytes64(word_add sp (word 248))) s = r19)
     (\s. read PC s = lr /\ read SP s = word_add sp (word 256) /\
          read X29 s = fp /\ read X30 s = lr /\ read X23 s = r23 /\
          read X22 s = r22 /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19)
     (MAYCHANGE [PC; SP; X8; X19; X20; X21; X22; X23; X29; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16] ,,
      MAYCHANGE [memory :> bytes(out,32); memory :> bytes(sp,129)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
  ARM_SIM_TAC SHA_RESULT_RETURN_EXEC (1--65));;

let SHA_INPUT_SHORT_RETURN_EXEC =
  sha_method_slice "sha_input_short_return" sha_input_mc 56 24;;
let SHA_INPUT_BLOCKS_RETURN_EXEC =
  sha_method_slice "sha_input_blocks_return" sha_input_mc 200 20;;

(* The two input paths store their actual new cursor value. Both snippets
 * restore the caller's SP, LR and nonvolatile registers after memcpy returns. *)
let sha_input_return short exec =
  let code,bytes,steps,newpos,regs =
    if short then `sha_input_short_return:byte list`,24,6,`n + pos:num`,
                  `\s:armstate. read X21 s = word pos`
    else `sha_input_blocks_return:byte list`,20,5,`n:num`,`\s:armstate. T` in
  let stmt = subst [code,`code:byte list`;mk_small_numeral bytes,`k:num`;
                    newpos,`newpos:num`;regs,`regs:armstate->bool`]
   `aligned 16 sp /\ newpos < 64 /\
    nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (obj,105) (word pc,k)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) code /\ read PC s = word pc /\
          read SP s = sp /\ read X19 s = obj /\ read X20 s = word n /\ regs s /\
          read (memory :> bytes64 sp) s = fp /\
          read (memory :> bytes64(word_add sp (word 8))) s = lr /\
          read (memory :> bytes64(word_add sp (word 16))) s = r22 /\
          read (memory :> bytes64(word_add sp (word 24))) s = r21 /\
          read (memory :> bytes64(word_add sp (word 32))) s = r20 /\
          read (memory :> bytes64(word_add sp (word 40))) s = r19)
     (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\
          read X29 s = fp /\ read X30 s = lr /\ read X22 s = r22 /\ read X21 s = r21 /\
          read X20 s = r20 /\ read X19 s = r19 /\
          read (memory :> bytes8(word_add obj (word 104))) s = word newpos)
     (MAYCHANGE [PC; SP; X19; X20; X21; X22; X29; X30] ,,
      MAYCHANGE [memory :> bytes(obj,105)] ,, MAYCHANGE [events])` in
  prove(list_mk_forall([
    `pc:num`;`sp:int64`;`obj:int64`;`n:num`;`pos:num`;
    `fp:int64`;`lr:int64`;`r22:int64`;`r21:int64`;`r20:int64`;`r19:int64`],stmt),
        REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
        ARM_SIM_TAC exec (1--steps) THEN REWRITE_TAC[GSYM WORD_ADD] THEN SIMP_TAC[WORD_ZX_WORD_SIMPLE; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let SHA_INPUT_SHORT_RETURNS = sha_input_return true SHA_INPUT_SHORT_RETURN_EXEC;;
let SHA_INPUT_BLOCKS_RETURN = sha_input_return false SHA_INPUT_BLOCKS_RETURN_EXEC;;

let SHA_INPUT_SHORT_CALL_EXEC =
  sha_method_slice "sha_input_short_call" sha_input_mc 0 56;;

(* A valid live cursor combined with a short input cannot fill a block.
 * The real first BL therefore enters memcpy at the in-object append slot. *)
let SHA_INPUT_SHORT_MEMCPY_CALL = prove
 (`!pc sp obj src n pos fp lr r22 r21 r20 r19.
     aligned 16 sp /\ n + pos < 64 /\
     nonoverlapping (sp,48) (word pc,56) /\ nonoverlapping (sp,48) (obj,105)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) sha_input_short_call /\ read PC s = word pc /\
           read SP s = word_add sp (word 48) /\ C_ARGUMENTS [obj;src;word n] s /\
           read X29 s = fp /\ read X30 s = lr /\ read X22 s = r22 /\
           read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
           read (memory :> bytes8(word_add obj (word 104))) s = word pos)
      (\s. read PC s = word(pc + 305872) /\ read SP s = sp /\ read X30 s = word(pc+56) /\
           C_ARGUMENTS [word_add obj (word(40 + pos));src;word n] s /\
           read X19 s = obj /\ read X20 s = word n /\ read X21 s = word pos /\
           read (memory :> bytes64 sp) s = fp /\
           read (memory :> bytes64(word_add sp (word 8))) s = lr /\
           read (memory :> bytes64(word_add sp (word 16))) s = r22 /\
           read (memory :> bytes64(word_add sp (word 24))) s = r21 /\
           read (memory :> bytes64(word_add sp (word 32))) s = r20 /\
           read (memory :> bytes64(word_add sp (word 40))) s = r19)
      (MAYCHANGE [PC; SP; X0; X8; X9; X19; X20; X21; X29; X30] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,48)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `pos < 256 /\ n < 2 EXP 64 /\ pos < 2 EXP 64 /\ pos <= 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC SHA_INPUT_SHORT_CALL_EXEC (1--10) THEN
  SUBGOAL_THEN `(word_zx(word_zx(word pos:byte):int32):int64) = word pos` ASSUME_TAC THENL
   [ASM_SIMP_TAC[WORD_ZX_WORD; DIMINDEX_8; DIMINDEX_32; MOD_LT; ARITH;
                 ARITH_RULE `p < 256 ==> p < 4294967296`] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word pos:int64) = pos /\ val(word n:int64) = n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN ASM_REWRITE_TAC[DIMINDEX_64] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub (word 64) (word pos):int64) <= n)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC SHA_INPUT_SHORT_CALL_EXEC (11--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let SHA_RESULT_POSTCOMPRESS_EXEC = sha_method_slice "sha_result_postcompress" sha_result_mc 172 296;;
let SHA_RESULT_POSTCOMPRESS_RETURNS = prove
 (`!pc sp out obj fp lr r19 r20 r21 r22 r23.
    pc = 0xb428fc /\ aligned 16 sp /\ nonoverlapping (out,32) (sp,256) /\
    nonoverlapping (obj,105) (out,32) /\ nonoverlapping (obj,105) (sp,256) /\
    ALLPAIRS nonoverlapping [(sp,129);(out,32);(obj,105)] [(word pc,296)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_result_postcompress /\ read PC s = word pc /\
          read X21 s = obj /\ read X20 s = word 32 /\
          read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
          read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
          read SP s = sp /\ read X29 s = word_add sp (word 192) /\ read X19 s = out /\
          read (memory :> bytes64(word_add sp (word 192))) s = fp /\
          read (memory :> bytes64(word_add sp (word 200))) s = lr /\
          read (memory :> bytes64(word_add sp (word 208))) s = r23 /\
          read (memory :> bytes64(word_add sp (word 224))) s = r22 /\
          read (memory :> bytes64(word_add sp (word 232))) s = r21 /\
          read (memory :> bytes64(word_add sp (word 240))) s = r20 /\
          read (memory :> bytes64(word_add sp (word 248))) s = r19)
     (\s. read PC s = lr /\ read SP s = word_add sp (word 256) /\
          read X29 s = fp /\ read X30 s = lr /\ read X23 s = r23 /\
          read X22 s = r22 /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
          read (memory :> bytes128 obj) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
          read (memory :> bytes128(word_add obj (word 16))) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
          read (memory :> bytes64(word_add obj (word 32))) s = word 0 /\
          read (memory :> bytes8(word_add obj (word 104))) s = word 0)
     (MAYCHANGE [PC; SP; X8; X19; X20; X21; X22; X23; X29; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(out,32); memory :> bytes(sp,129); memory :> bytes(obj,105)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN DISCH_THEN(fun pre ->
  STRIP_ASSUME_TAC(CONJUNCT2 pre) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC SHA_RESULT_POSTCOMPRESS_EXEC (1--2) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_comb(lhs(concl th)) && rator(lhs(concl th)) = `read X8`
    then ASSUME_TAC(CONV_RULE (RAND_CONV(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
            (REWRITE_RULE[CONJUNCT1 pre] th))
    else failwith "expected IV address") THEN
  ARM_STEPS_TAC SHA_RESULT_POSTCOMPRESS_EXEC (3--74) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
