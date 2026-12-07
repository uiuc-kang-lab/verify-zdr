let BF16_CCMP_CARRY = prove
 (`!x y:int64. &(val x) - &(val y):int = &(val(word_sub x y)) <=> val y <= val x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_VAL_WORD_SUB_CASES;INT_OF_NUM_LE;DIMINDEX_64] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let CANDIDATE_BF16_EMBED_RETURN = prove
 (`!pc sp desc model row dst token raw fp lr.
    token<151936 /\ aligned 16 sp /\ row=word_add model (word(2048*token)) /\
    ALLPAIRS nonoverlapping [(sp,16)] [(word pc,568);(desc,24);(row,2048);(dst,4096)] /\
    ALLPAIRS nonoverlapping [(dst,4096)] [(word pc,568);(row,2048)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) model_embedding_mc /\
          read PC s=word pc /\ read SP s=word_add sp (word 16) /\
          read X0 s=desc /\ read X1 s=word token /\ read X2 s=dst /\ read X3 s=word 1024 /\
          read X29 s=fp /\ read X30 s=lr /\
          read(memory :> bytes64 desc) s=word 2 /\
          read(memory :> bytes64(word_add desc (word 8))) s=model /\
          read(memory :> bytes64(word_add desc (word 16))) s=word 311164928 /\
          (!k. k<2048 ==> read(memory :> bytes8(word_add row (word k))) s=raw k))
     (\s. read PC s=lr /\ read SP s=word_add sp (word 16) /\ read X29 s=fp /\ read X30 s=lr /\
          (!j. j<1024 ==> read(memory :> bytes32(word_add dst (word(4*j)))) s =
                           model_bf16_bits (raw(2*j)) (raw(2*j+1))))
     (MAYCHANGE [PC;SP;X0;X1;X2;X8;X9;X10;X11;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,16);memory :> bytes(dst,4096)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN STRIP_TAC THEN
  VAL_INT64_TAC `token:num` THEN VAL_INT64_TAC `2048*token:num` THEN VAL_INT64_TAC `2048*token+2048:num` THEN
  SUBGOAL_THEN `2048*token <= 2048*token+2048 /\
                ~(311164928 <= 2048*token+2048 /\ ~(2048*token+2048=311164928))`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC MODEL_EMBED_EXEC (1--9) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_MUL;GSYM WORD_ADD]) THEN
  ARM_STEPS_TAC MODEL_EMBED_EXEC (10--13) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SHL_WORD;GSYM WORD_MUL;GSYM WORD_ADD;
    ARITH_RULE `2 EXP 1 * (1024*t)=2048*t`;
    ARITH_RULE `2 EXP 1 * (1024+1024*t)=2048*t+2048`]) THEN
  ARM_STEPS_TAC MODEL_EMBED_EXEC [14] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `val(word token:int64)=token`;ADD_CLAUSES;
    ARITH_RULE `2*(1024*t)=2048*t`; ARITH_RULE `2*(1024+1024*t)=2048*t+2048`;
    BF16_CCMP_CARRY;VAL_WORD_SUB_EQ_0;ASSUME `val(word(2048*token):int64)=2048*token`;
    ASSUME `val(word(2048*token+2048):int64)=2048*token+2048`;
    WORD_REDUCE_CONV `val(word 311164928:int64)`;
    ARITH_RULE `2048*t<=2048*t+2048`]) THEN
  let carry=REWRITE_RULE[ASSUME `val(word(2048*token+2048):int64)=2048*token+2048`;
      WORD_REDUCE_CONV `val(word 311164928:int64)`]
     (SPECL [`word(2048*token+2048):int64`;`word 311164928:int64`] BF16_CCMP_CARRY) in
  RULE_ASSUM_TAC(REWRITE_RULE[carry;ASSUME
    `~(311164928<=2048*token+2048 /\ ~(2048*token+2048=311164928))`]) THEN
  ARM_STEPS_TAC MODEL_EMBED_EXEC (15--22) THEN
  MP_TAC(SPECL[`pc:num`;`row:int64`;`dst:int64`;`raw:num->byte`] CANDIDATE_BF16_EMBED_LOOP_1024) THEN
  ANTS_TAC THENL [CONJ_TAC THEN ASM_MESON_TAC[NONOVERLAPPING_SYM];ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS;model_embedding_ready] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARM_BIGSTEP_TAC MODEL_EMBED_EXEC "s23" THENL
   [REWRITE_TAC[WORD_ADD_0;LT;ARITH_RULE `2*1024*t=2048*t`;
      ARITH_RULE `2 EXP 1*(1024+1024*t)=2048+2048*t`;
      ARITH_RULE `2 EXP 1*1024*t=2048*t`;WORD_ADD;
      WORD_RULE `word_sub (word_add x y) y = x`];
    ARM_STEPS_TAC MODEL_EMBED_EXEC [24;25] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
