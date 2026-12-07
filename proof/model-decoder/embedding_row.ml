let model_embedding_ready = new_definition
 `model_embedding_ready row dst raw i (s:armstate) <=>
    read X9 s=row /\ read X1 s=word 2048 /\ read X10 s=word 2048 /\
    read X0 s=word(2*i) /\ read X2 s=word_add dst (word(4*i)) /\
    (!k. k<2048 ==> read(memory :> bytes8(word_add row (word k))) s = raw k) /\
    (!j. j<i ==> read(memory :> bytes32(word_add dst (word(4*j)))) s =
                  model_bf16_bits (raw(2*j)) (raw(2*j+1))) /\
    (i=0 \/ (read ZF s <=> i=1024))`;;

let CANDIDATE_BF16_EMBED_LOOP_1024 = prove
 (`!pc row dst raw. nonoverlapping (word pc,568) (dst,4096) /\ nonoverlapping (row,2048) (dst,4096)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) model_embedding_mc /\ read PC s=word(pc+272) /\
           model_embedding_ready row dst raw 0 s)
      (\s. read PC s=word(pc+412) /\
           !j. j<1024 ==> read(memory :> bytes32(word_add dst (word(4*j)))) s =
                          model_bf16_bits (raw(2*j)) (raw(2*j+1)))
      (MAYCHANGE [PC;X0;X2;X8;X11] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(dst,4096)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP_TAC `1024` `pc+272` `pc+324` `\i s. model_embedding_ready row dst raw i s` THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN SUBSUMED_MAYCHANGE_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[model_embedding_ready] THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL[`pc:num`;`i:num`;`row:int64`;`word_add dst (word(4*i)):int64`;
      `(raw:num->byte)(2*i)`;`(raw:num->byte)(2*i+1)`] CANDIDATE_BF16_EMBED_LANE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC MODEL_EMBED_EXEC "s1" THEN
    TRY(ASM_SIMP_TAC[ARITH_RULE `i<1024 ==> 2*i<2048 /\ 2*i+1<2048`] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `4*i+4=4*(i+1)`];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num=i` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[model_embedding_ready] THEN ARM_SIM_TAC MODEL_EMBED_EXEC [1] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[model_embedding_ready] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN ARM_SIM_TAC MODEL_EMBED_EXEC [1;2] THEN ASM_REWRITE_TAC[]]);;
