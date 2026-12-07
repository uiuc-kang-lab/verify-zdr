(* The frame proof follows the linked software compression loop. Arithmetic
   round values are immaterial to termination and the write footprint. *)
let candidate_compress_mc = define_word_list "candidate_compress_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_COMPRESS_BIN")));;
let CANDIDATE_COMPRESS_EXEC = ARM_MK_EXEC_RULE candidate_compress_mc;;

let candidate_compress_abi =
  [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_GPRS;
   MODIFIABLE_SIMD_REGS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS];;

let candidate_round_frame =
  `MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;
              X16;X17;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
   MAYCHANGE [memory :> bytes(word_add sp (word 16),64);
              memory :> bytes(word_add sp (word 88),8)]`;;

let CANDIDATE_COMPRESS_ROUND =
  let keep = [`nonoverlapping (a:int64,n) (b:int64,m)`; `aligned 16 (sp:int64)`; `read SP s = sp`;
      `read (memory :> bytes64 (word_add sp (word 8))) s = stop`;
      `read (memory :> bytes64 (word_add sp (word 88))) s = block`] in
  let one step =
    let offset = 60 + 4 * (step - 1) in
    let track = (if offset < 312 || offset >= 7608 then [`read X1 s = block`] else []) @
                (if offset >= 7780 then [`read X11 s = stop`; `read ZF s = flag`] else []) in
    ARM_QUICKSTEP_TAC CANDIDATE_COMPRESS_EXEC (keep @ track) ("s" ^ string_of_int step) in
  prove(vsubst [mk_abs(`sp:int64`,candidate_round_frame),`fr:int64->armstate->armstate->bool`]
    `!pc sp block stop. aligned 16 sp /\ nonoverlapping (word pc,7880) (sp,176)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_compress_mc /\
            read PC s = word(pc + 60) /\ read SP s = sp /\ read X1 s = block /\
            read (memory :> bytes64(word_add sp (word 8))) s = stop)
       (\s. read PC s = word(pc + 7824) /\ read X1 s = word_add block (word 64) /\
            (read ZF s <=> word_add block (word 64) = stop))
       (fr sp)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC(SOME_FLAGS::(!simulation_precanon_thms)) THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY one (1--1941) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ]);;

let candidate_core_frame =
  `MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;
              X16;X17;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
   MAYCHANGE [memory :> bytes(sp,80);memory :> bytes(word_add sp (word 88),8)]`;;

let CANDIDATE_COMPRESS_CORE =
  prove(vsubst [mk_abs(`sp:int64`,candidate_core_frame),`fr:int64->armstate->armstate->bool`]
    `!pc sp obj data k.
      aligned 16 sp /\ nonoverlapping (word pc,7880) (sp,176) /\ k < 2 EXP 58
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_compress_mc /\
            read PC s = word(pc+28) /\ read SP s = sp /\ C_ARGUMENTS [obj;data;word k] s)
       (\s. read PC s = word(pc+7828) /\ read (memory :> bytes64 sp) s = obj)
       (fr sp)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    VAL_INT64_TAC `k:num` THEN ASM_CASES_TAC `k = 0` THENL
     [ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CANDIDATE_COMPRESS_EXEC (1--6); ALL_TAC] THEN
    ENSURES_WHILE_UP_TAC `k:num` `pc+60` `pc+7824`
     `\i s. read SP s = sp /\ read X1 s = word_add data (word(64*i)) /\
            read (memory :> bytes64 sp) s = obj /\
            read (memory :> bytes64(word_add sp (word 8))) s = word_add data (word(64*k)) /\
            (i = 0 \/ (read ZF s <=> i = k))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ARM_SIM_TAC CANDIDATE_COMPRESS_EXEC (1--8) THEN
      ASM_REWRITE_TAC[WORD_ADD_0;MULT_CLAUSES;word_shl;WORD_EQ_0] THEN
      CONV_TAC WORD_RULE;
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`pc:num`;`sp:int64`;`word_add data (word (64*i)):int64`;
                    `word_add data (word(64*k)):int64`] CANDIDATE_COMPRESS_ROUND) THEN
      ASM_REWRITE_TAC[SOME_FLAGS] THEN
      ARM_ENSURES_SUBSUBLEMMA_TAC [CONJ (fst CANDIDATE_COMPRESS_EXEC) TRUTH] "s0" "s1" THEN
      ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; LEFT_ADD_DISTRIB; MULT_CLAUSES;
        WORD_RULE `word_add (a:int64) x = word_add a y <=> x = y`] THEN
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD;DIMINDEX_64] THEN
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < k /\ k < 2 EXP 58 ==> 64*i+64 < 2 EXP 64`;
                   ARITH_RULE `k < 2 EXP 58 ==> 64*k < 2 EXP 64`] THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CANDIDATE_COMPRESS_EXEC [1];
      ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CANDIDATE_COMPRESS_EXEC [1]]);;

let CANDIDATE_COMPRESS_SUBROUTINE_FRAME = prove
 (`!pc sp obj data k lr.
    aligned 16 sp /\ k < 2 EXP 58 /\
    nonoverlapping (word pc,7880) (sp,176) /\
    nonoverlapping (word pc,7880) (obj,32) /\ nonoverlapping (obj,32) (sp,176)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_compress_mc /\
           read PC s = word pc /\ read SP s = word_add sp (word 176) /\
           C_ARGUMENTS [obj;data;word k] s /\ read X30 s = lr)
      (\s. read PC s = lr)
      (MAYCHANGE [X18] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(obj,32); memory :> bytes(sp,176)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC(C_ARGUMENTS::candidate_compress_abi) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("save_" ^ fst(dest_const c)) c)
     [`X19`;`X20`;`X21`;`X22`;`X23`;`X24`;`X25`;`X26`;`X27`;`X28`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CANDIDATE_COMPRESS_EXEC (1--7) THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`obj:int64`;`data:int64`;`k:num`] CANDIDATE_COMPRESS_CORE) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN ARM_BIGSTEP_TAC CANDIDATE_COMPRESS_EXEC "s8" THEN
  ARM_STEPS_TAC CANDIDATE_COMPRESS_EXEC (9--21) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
