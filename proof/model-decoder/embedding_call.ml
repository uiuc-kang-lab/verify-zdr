(* Normal entry of Decoder::step through the linked call to Weights::embedding. *)
needs "arm/proofs/base.ml";;

let model_step_embed_mc = define_word_list "model_step_embed_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_EMBED_STEP_BIN")));;
let MODEL_STEP_EMBED_EXEC = ARM_MK_EXEC_RULE model_step_embed_mc;;

let CANDIDATE_BF16_STEP_EMBEDDING_CALL_REL = prove
 (`!pc sp obj model token pos cap.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,8576)]
      [(obj,104);(word pc,248)] /\
    val(token:int64) < 151936 /\ val(pos:int64) < val(cap:int64)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) model_step_embed_mc /\
           read PC s = word pc /\ read SP s = word_add sp (word 8576) /\
           read X0 s = obj /\ read X1 s = token /\ read X3 s = word 151936 /\
           read (memory :> bytes64 obj) s = word 2 /\
           read (memory :> bytes64(word_add obj (word 8))) s = model /\
           read (memory :> bytes64(word_add obj (word 16))) s = word 1192099840 /\
           read (memory :> bytes64(word_add obj (word 40))) s = pos /\
           read (memory :> bytes64(word_add obj (word 96))) s = cap)
      (\s. read PC s = word(pc+18446744073709537164) /\ read X30 s = word(pc+248) /\
           read SP s = sp /\ read X0 s = word_add sp (word 272) /\
           read X1 s = token /\ read X2 s = word_add obj (word 104) /\
           read X3 s = word 1024 /\
           read (memory :> bytes64(word_add sp (word 272))) s = word 2 /\
           read (memory :> bytes64(word_add sp (word 280))) s = model /\
           read (memory :> bytes64(word_add sp (word 288))) s = word 311164928)
      (MAYCHANGE [PC;SP;X0;X2;X3;X8;X9;X10;X19;X20;X22;X29;X30] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,8576)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(151935 <= val(token:int64) /\ ~(val(word_sub token (word 151935):int64) = 0)) /\
               ~(val(cap:int64) <= val(pos:int64))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ARM_SIM_TAC MODEL_STEP_EMBED_EXEC (1--46) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let CANDIDATE_BF16_STEP_EMBEDDING_CALL = CONV_RULE (DEPTH_CONV (CHANGED_CONV WORD_REDUCE_CONV))
  (CONV_RULE NUM_REDUCE_CONV (SPEC `0xb3dcfc` CANDIDATE_BF16_STEP_EMBEDDING_CALL_REL));;
