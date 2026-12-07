let BF16_CODE_AS_MEMORY = prove
 (`!s p mc. aligned_bytes_loaded s p mc <=>
    4 divides val p /\ read (memory :> bytes(p,LENGTH mc)) s = num_of_bytelist mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE;through;read] THEN
  AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
    SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]);;

let BF16_EMBED_IMAGE = GEN_ALL(REWRITE_RULE[
    CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` model_embedding_mc)]
    (ISPECL[`s:armstate`;`word 0xb3a488:int64`;`model_embedding_mc:byte list`] BF16_CODE_AS_MEMORY));;

let CANDIDATE_BF16_INITIAL_ACTIVATION = prove
 (`!sp small obj model row dst token pos cap raw.
    aligned 16 sp /\ aligned 16 small /\ word_add small (word 16)=sp /\
    token<151936 /\ val(pos:int64)<val(cap:int64) /\
    row=word_add model (word(2048*token)) /\ dst=word_add obj (word 104) /\
    ALLPAIRS nonoverlapping [(sp,8576);(small,16);(dst,4096)]
      [(word 0xb3dcfc,248);(word 0xb3a488,568);(row,2048)] /\
    ALLPAIRS nonoverlapping [(sp,8576);(small,16)] [(obj,69736)] /\
    nonoverlapping (small,16) (sp,8576)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0xb3dcfc) model_step_embed_mc /\
           aligned_bytes_loaded s (word 0xb3a488) model_embedding_mc /\
           read PC s=word 0xb3dcfc /\ read SP s=word_add sp (word 8576) /\
           read X0 s=obj /\ read X1 s=word token /\ read X3 s=word 151936 /\
           read(memory :> bytes64 obj) s=word 2 /\
           read(memory :> bytes64(word_add obj (word 8))) s=model /\
           read(memory :> bytes64(word_add obj (word 16))) s=word 1192099840 /\
           read(memory :> bytes64(word_add obj (word 40))) s=pos /\
           read(memory :> bytes64(word_add obj (word 96))) s=cap /\
           (!k. k<2048 ==> read(memory :> bytes8(word_add row (word k))) s=raw k))
      (\s. read PC s=word 0xb3ddf4 /\ read SP s=sp /\
           (!j. j<1024 ==> read(memory :> bytes32(word_add dst (word(4*j)))) s =
                            model_bf16_bits (raw(2*j)) (raw(2*j+1))))
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X8;X9;X10;X11;X19;X20;X22;X29;X30] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(sp,8576);memory :> bytes(small,16);memory :> bytes(dst,4096)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN STRIP_TAC THEN
   VAL_INT64_TAC `token:num` THEN REWRITE_TAC[BF16_EMBED_IMAGE] THEN ENSURES_INIT_TAC "s0" THEN
   MP_TAC(SPECL[`sp:int64`; `obj:int64`; `model:int64`; `word token:int64`; `pos:int64`; `cap:int64`]
     CANDIDATE_BF16_STEP_EMBEDDING_CALL) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
   REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC MODEL_STEP_EMBED_EXEC "s1" THEN
   TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   MP_TAC(SPECL[`0xb3a488`;`small:int64`;`word_add sp (word 272):int64`; `model:int64`;
      `row:int64`; `dst:int64`; `token:num`; `raw:num->byte`; `read X29 s1`; `word 0xb3ddf4:int64`]
      CANDIDATE_BF16_EMBED_RETURN) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
   REWRITE_TAC[SOME_FLAGS;BF16_EMBED_IMAGE] THEN ARM_BIGSTEP_TAC MODEL_STEP_EMBED_EXEC "s2" THEN
   REPEAT(FIRST [CONJ_TAC; REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC]) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
