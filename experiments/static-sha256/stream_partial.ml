(* No block is consumed when an update fits after the live prefix. The
   original prefix and new source bytes occupy adjacent little-endian spans. *)
let SHA256_BUFFER_APPEND = prove
 (`!a p n s. read (memory :> bytes(a,p+n)) s =
             read (memory :> bytes(a,p)) s + 2 EXP (8*p) *
             read (memory :> bytes(word_add a (word p),n)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE]);;

let CANDIDATE_SHA256_INPUT_APPEND_SHORT =
  let step i =
    let sn = "s" ^ string_of_int i in
    ARM_VERBOSE_SUBSTEP_TAC SHA_INPUT_PREFIX_EXEC [CONJ (fst CANDIDATE_MEMCPY_EXEC) TRUTH] sn THEN
    DISCARD_OLDSTATE_TAC sn THEN CLARIFY_TAC in
  prove
 (`!pc sp obj src n pos old data st counter lr.
    aligned 16 sp /\ pos+n < 64 /\ val obj + 105 < 2 EXP 64 /\
    nonoverlapping (obj,105) (sp,48) /\ ALLPAIRS nonoverlapping [(sp,48);(obj,105)]
       [(src,n);(word pc,220);(word(pc+305872),188)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word pc /\
          aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
          read SP s = word_add sp (word 48) /\ read X30 s = lr /\ C_ARGUMENTS [obj;src;word n] s /\
          sha256_state_at obj st s /\ read (memory :> bytes64(word_add obj (word 32))) s = counter /\
          read (memory :> bytes8(word_add obj (word 104))) s = word pos /\
          read (memory :> bytes(word_add obj (word 40),pos)) s = old /\ read (memory :> bytes(src,n)) s = data)
     (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\ sha256_state_at obj st s /\
          read (memory :> bytes64(word_add obj (word 32))) s = counter /\
          read (memory :> bytes8(word_add obj (word 104))) s = word(pos+n) /\
          read (memory :> bytes(word_add obj (word 40),pos+n)) s = old + 2 EXP (8*pos) * data)
     (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(sp,48)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
  REWRITE_TAC(C_ARGUMENTS::SHA256_MEM_FIELDS::candidate_compress_abi) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("save_" ^ fst(dest_const c)) c)
    [`X19`;`X20`;`X21`;`X22`;`X29`] THEN
  SUBGOAL_THEN `pos < 256 /\ n < 2 EXP 64 /\ pos < 2 EXP 64 /\ pos <= 64 /\ n <= 64 /\ n < 64-pos`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY step (1--10) THEN
  SUBGOAL_THEN `(word_zx(word_zx(word pos:byte):int32):int64) = word pos` ASSUME_TAC THENL
   [ASM_SIMP_TAC[WORD_ZX_WORD;DIMINDEX_8;DIMINDEX_32;MOD_LT;ARITH;ARITH_RULE `p < 256 ==> p < 4294967296`];ALL_TAC] THEN
  SUBGOAL_THEN `val(word pos:int64) = pos /\ val(word n:int64) = n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub (word 64) (word pos):int64) <= n)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY step (11--14) THEN
  MP_TAC(SPECL [`n:num`;`pc+305872`;`word_add obj (word(40+pos)):int64`;`src:int64`;
                `word(pc+56):int64`;`data:num`] CANDIDATE_MEMCPY_BOUNDED_COPY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC candidate_compress_abi THEN ARM_BIGSTEP_TAC SHA_INPUT_PREFIX_EXEC "s15" THEN
  TRY (ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN NO_TAC) THEN
  ARM_STEPS_TAC SHA_INPUT_PREFIX_EXEC (16--21) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[SHA256_BUFFER_APPEND;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REWRITE_TAC[WORD_ZX_WORD;DIMINDEX_64;DIMINDEX_32;DIMINDEX_8] THEN
  SUBGOAL_THEN `n+pos < 2 EXP 64 /\ n+pos < 2 EXP 32 /\ n+pos < 2 EXP 8`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_SIMP_TAC[MOD_LT;ADD_SYM]]);;
