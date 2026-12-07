let CHACHA20_STREAM_COUNTER_FIELD=prove(
 `!v. chacha20_counter v = FST(SND(SND(SND v)))`, REWRITE_TAC[FORALL_PAIR_THM;chacha20_counter]);;

let CANDIDATE_CHACHA20_STREAM_SHORT_GENERATE = prove
 (`!pc sp core dst len v lr.
    pc=0xb44cd4 /\ 0<len /\ len<64 /\ val(chacha20_counter v)<2 EXP 32-1 /\
    chacha20_stream_geometry pc sp core dst len ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word pc /\
          aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
          aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
          read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word len /\
          read X30 s=lr /\ read (memory :> bytes8(word_add core (word 128))) s=word 0 /\ chacha20_words_at core v s)
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word(pc+440) /\ read SP s=sp /\
          read X19 s=core /\ read X20 s=dst /\ read X21 s=word len /\ read X22 s=word len /\ read X23 s=word 0 /\
          read (memory :> bytes64(word_add sp (word 40))) s=lr /\
          chacha20_words_at (word_add core (word 64)) (chacha20_block v) s /\
          read (memory :> bytes32(word_add core (word 48))) s=word_add (chacha20_counter v) (word 1))
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X21;X22;X23;X29;X30] ,,
      MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(word_sub sp (word 176),176);
                 memory :> bytes(word_sub sp (word 16),16);memory :> bytes(word_add core (word 48),4);memory :> bytes(word_add core (word 64),64)] ,, MAYCHANGE [events])`,
  let rules=[SOME_FLAGS;CHACHA20_STREAM_BULK_IMAGE;SNOW_STREAM_BLOCK_IMAGE;
             CHACHA20_MEMORY_WORD_FIELDS;chacha20_stream_geometry;ALLPAIRS;ALL;CHACHA20_STREAM_COUNTER_FIELD] in
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`))) in
  REPEAT GEN_TAC THEN REWRITE_TAC rules THEN DISCH_THEN(fun g->let fixed=CONJUNCT1 g in STRIP_ASSUME_TAC(CONJUNCT2 g) THEN
  SUBGOAL_THEN `(len+63) DIV 64=1 /\ len DIV 64=0 /\ len MOD 64=len /\ len<2 EXP 63 /\ val(word len:int64)=len`
    STRIP_ASSUME_TAC THENL [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN ASM_SIMP_TAC[DIV_LT;MOD_LT;ARITH_RULE `len<64 ==> len<2 EXP 64`] THEN
      CONJ_TAC THENL [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `len-1` THEN ASM_ARITH_TAC;ASM_ARITH_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `word_and (word len:int64) (word 0x7fffffffffffffc0)=word 0` ASSUME_TAC THENL
   [SUBGOAL_THEN `word len:int64=word_and (word len) (word 63)` (fun t->GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [t]) THENL
      [ASM_SIMP_TAC[CHACHA20_STREAM_MASK63]; REWRITE_TAC[GSYM WORD_AND_ASSOC] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[WORD_AND_0]];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `read (memory :> bytes32(word_add core (word 48))) s0=chacha20_counter v` ASSUME_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[CHACHA20_MEMORY_WORD_FIELDS] CHACHA20_STREAM_WORDS_COUNTER) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`core:int64`;`dst:int64`;`len:num`;mk_comb(`chacha20_counter`,v);`lr:int64`] CANDIDATE_CHACHA20_STREAM_FRESH_BULK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[fixed;CHACHA20_STREAM_COUNTER_FIELD] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC rules THEN ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s1" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`0xb44358`;`word_sub sp (word 176):int64`;`word_add sp (word 8):int64`;`word(pc+420):int64`] CANDIDATE_CHACHA20_BULK_EMPTY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
  REWRITE_TAC(rules@[WORD_RULE `word_add (word_sub sp (word 176)) (word 176):int64=sp`;
                     WORD_RULE `word_add (word_add sp (word 8)) (word 16):int64=word_add sp (word 24)`]) THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s2" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`core:int64`;`dst:int64`;`word len:int64`;`word len:int64`;v] CANDIDATE_CHACHA20_STREAM_GENERATE_TAIL) THEN
  ANTS_TAC THENL [REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST[ACCEPT_TAC fixed;ASM_REWRITE_TAC[] THEN NO_TAC;ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC THEN NO_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
  REWRITE_TAC rules THEN ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s3" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
