(* Direct native control flow of the linked BF16 model constructor. *)
needs "arm/proofs/base.ml";;

let model_decoder_mc = define_word_list "model_decoder_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_DECODER_BIN")));;
let MODEL_DECODER_EXEC = ARM_MK_EXEC_RULE model_decoder_mc;;

let BF16_CONTEXT_GUARD = prove
 (`!cap:int64.
    (2 EXP 64 <= val(word_sub (cap:int64) (word 2049)) + 2049 /\
     ~(val(word_add (word_sub (cap:int64) (word 2049)) (word 2049)) = 0)) <=>
    0 < val cap /\ val cap <= 2048`,
  GEN_TAC THEN REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y=x`;VAL_WORD_SUB_CASES;
    DIMINDEX_64;VAL_WORD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `cap:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let BF16_CACHE_LENGTH = prove
 (`!cap:int64. word_sub (word_shl cap 16) (word_shl cap 13) =
               word(57344 * val cap)`,
  GEN_TAC THEN REWRITE_TAC[word_shl] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `57344 * n = n * 65536 - n * 8192`] THEN
  SIMP_TAC[WORD_SUB;ARITH_RULE `n * 8192 <= n * 65536`]);;

let CANDIDATE_BF16_WEIGHT_ERROR = prove
 (`!pc nbytes out lr.
     ~(nbytes = word 1192099840) /\ nonoverlapping (word pc,248) (out,9)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) model_decoder_mc /\ read PC s = word pc /\
            read X1 s = nbytes /\ read X8 s = out /\ read X30 s = lr)
       (\s. read PC s = lr /\ read (memory :> bytes64 out) s = word_not(word 0) /\
            read (memory :> bytes8(word_add out (word 8))) s = word 0)
       (MAYCHANGE [PC;X9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(out,9)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(word_sub nbytes (word 1192099840):int64)=0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ];ALL_TAC] THEN
  ARM_SIM_TAC MODEL_DECODER_EXEC (1--7) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let CANDIDATE_BF16_CONTEXT_ERROR = prove
 (`!pc cap out lr.
     (val(cap:int64) = 0 \/ 2048 < val cap) /\ nonoverlapping (word pc,248) (out,9)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) model_decoder_mc /\ read PC s = word pc /\
            read X1 s = word 1192099840 /\ read X4 s = cap /\ read X8 s = out /\ read X30 s = lr)
       (\s. read PC s = lr /\ read (memory :> bytes64 out) s = word_not(word 0) /\
            read (memory :> bytes8(word_add out (word 8))) s = word 2)
       (MAYCHANGE [PC;X9;X10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(out,9)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `~(2 EXP 64 <= val(word_sub (cap:int64) (word 2049)) + 2049 /\
    ~(val(word_add (word_sub (cap:int64) (word 2049)) (word 2049))=0))` ASSUME_TAC THENL
   [REWRITE_TAC[BF16_CONTEXT_GUARD] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ARM_SIM_TAC MODEL_DECODER_EXEC (1--11) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let CANDIDATE_BF16_CACHE_ERROR = prove
 (`!pc cap cells out lr.
     0 < val(cap:int64) /\ val cap <= 2048 /\
     ~(cells = word(57344 * val cap)) /\ nonoverlapping (word pc,248) (out,9)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) model_decoder_mc /\ read PC s = word pc /\
            read X1 s = word 1192099840 /\ read X3 s = cells /\ read X4 s = cap /\
            read X8 s = out /\ read X30 s = lr)
       (\s. read PC s = lr /\ read (memory :> bytes64 out) s = word_not(word 0) /\
            read (memory :> bytes8(word_add out (word 8))) s = word 1)
       (MAYCHANGE [PC;X9;X10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(out,9)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP 64 <= val(word_sub (cap:int64) (word 2049)) + 2049 /\
    ~(val(word_add (word_sub (cap:int64) (word 2049)) (word 2049))=0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BF16_CONTEXT_GUARD];ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub (cells:int64)
      (word_sub (word_shl (cap:int64) 16) (word_shl cap 13)))=0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BF16_CACHE_LENGTH;VAL_WORD_SUB_EQ_0;VAL_EQ];ALL_TAC] THEN
  ARM_SIM_TAC MODEL_DECODER_EXEC (1--15) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

(* After the ordinary memset returns, the constructor writes the descriptor
   and restores the caller's entire saved state. No calls remain on this path. *)
let CANDIDATE_BF16_DESCRIPTOR_RETURN = prove
 (`!pc sp out model cache cells cap fp lr r19 r20 r21 r22 r23.
     pc=0xb3dc04 /\ aligned 16 sp /\
     ALLPAIRS nonoverlapping [(out,104)] [(word pc,248);(word 0x200290,16);(sp,64)]
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) model_decoder_mc /\
           read PC s=word(pc+156) /\ read SP s=sp /\
           read X19 s=model /\ read X20 s=cache /\ read X21 s=out /\
           read X22 s=cap /\ read X23 s=cells /\
           read (memory :> bytes128(word 0x200290)) s=word(1192099840+2 EXP 64*28) /\
           read (memory :> bytes64 sp) s=fp /\
           read (memory :> bytes64(word_add sp (word 8))) s=lr /\
           read (memory :> bytes64(word_add sp (word 16))) s=r23 /\
           read (memory :> bytes64(word_add sp (word 32))) s=r22 /\
           read (memory :> bytes64(word_add sp (word 40))) s=r21 /\
           read (memory :> bytes64(word_add sp (word 48))) s=r20 /\
           read (memory :> bytes64(word_add sp (word 56))) s=r19)
      (\s. read PC s=lr /\ read SP s=word_add sp (word 64) /\
           read X29 s=fp /\ read X30 s=lr /\ read X19 s=r19 /\ read X20 s=r20 /\
           read X21 s=r21 /\ read X22 s=r22 /\ read X23 s=r23 /\
           read (memory :> bytes64 out) s=word 2 /\
           read (memory :> bytes64(word_add out (word 8))) s=model /\
           read (memory :> bytes128(word_add out (word 16))) s=word(1192099840+2 EXP 64*28) /\
           read (memory :> bytes64(word_add out (word 32))) s=cap /\
           read (memory :> bytes64(word_add out (word 40))) s=word 0 /\
           read (memory :> bytes64(word_add out (word 48))) s=word 0 /\
           read (memory :> bytes64(word_add out (word 56))) s=word 2048 /\
           read (memory :> bytes64(word_add out (word 64))) s=cache /\
           read (memory :> bytes64(word_add out (word 72))) s=cells /\
           read (memory :> bytes64(word_add out (word 80))) s=word 0 /\
           read (memory :> bytes8(word_add out (word 88))) s=word 1 /\
           read (memory :> bytes64(word_add out (word 96))) s=cap)
      (MAYCHANGE [PC;SP;X8;X9;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE [Q0] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(out,104)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN
   DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ENSURES_INIT_TAC "s0" THEN
     ARM_STEPS_TAC MODEL_DECODER_EXEC (1--2) THEN
     SUBGOAL_THEN `read X9 s2 = word 0x200000` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN
       REWRITE_TAC[] THEN TRY(CONV_TAC WORD_BLAST) THEN NO_TAC;
       ALL_TAC] THEN
     ARM_STEPS_TAC MODEL_DECODER_EXEC (3--18) THEN ENSURES_FINAL_STATE_TAC THEN
     ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV));;

let CANDIDATE_BF16_VALIDATED = prove
 (`!pc cap cells.
     0 < val(cap:int64) /\ val cap <= 2048 /\ cells = word(57344 * val cap)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) model_decoder_mc /\ read PC s=word pc /\
            read X1 s=word 1192099840 /\ read X3 s=cells /\ read X4 s=cap)
       (\s. read PC s=word(pc+76))
       (MAYCHANGE [PC;X9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
   SUBGOAL_THEN `2 EXP 64 <= val(word_sub (cap:int64) (word 2049)) + 2049 /\
     ~(val(word_add (word_sub (cap:int64) (word 2049)) (word 2049))=0)` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[BF16_CONTEXT_GUARD];ALL_TAC] THEN
   ARM_SIM_TAC MODEL_DECODER_EXEC (1--10) THEN REWRITE_TAC[BF16_CACHE_LENGTH]);;

(* Native setup at both direct call sites. SP on entry points just above the
   64-byte save area. The first call's LR is the second setup's entry. *)
let CANDIDATE_BF16_CACHE_CLEAR_CALL = prove
 (`!pc sp out model cache cells cap fp lr r19 r20 r21 r22 r23.
     aligned 16 sp /\ nonoverlapping (sp,64) (word pc,248)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) model_decoder_mc /\ read PC s=word(pc+76) /\
           read SP s=word_add sp (word 64) /\ read X8 s=out /\ read X0 s=model /\
           read X2 s=cache /\ read X3 s=cells /\ read X4 s=cap /\ read X30 s=lr /\
           read X29 s=fp /\ read X19 s=r19 /\ read X20 s=r20 /\ read X21 s=r21 /\
           read X22 s=r22 /\ read X23 s=r23)
      (\s. read PC s=word(pc+325548) /\ read X30 s=word(pc+136) /\ read SP s=sp /\
           read X0 s=cache /\ read X1 s=word 0 /\ read X2 s=word(4*val(cells:int64)) /\
           read X19 s=model /\ read X20 s=cache /\ read X21 s=out /\
           read X22 s=cap /\ read X23 s=cells /\
           read (memory :> bytes64 sp) s=fp /\
           read (memory :> bytes64(word_add sp (word 8))) s=lr /\
           read (memory :> bytes64(word_add sp (word 16))) s=r23 /\
           read (memory :> bytes64(word_add sp (word 32))) s=r22 /\
           read (memory :> bytes64(word_add sp (word 40))) s=r21 /\
           read (memory :> bytes64(word_add sp (word 48))) s=r20 /\
           read (memory :> bytes64(word_add sp (word 56))) s=r19)
      (MAYCHANGE [PC;SP;X0;X1;X2;X9;X19;X20;X21;X22;X23;X29;X30] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,64)])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC MODEL_DECODER_EXEC (1--15) THEN
   REWRITE_TAC[word_shl;ARITH;MULT_SYM]);;

let CANDIDATE_BF16_ACTIVATION_CLEAR_CALL = prove
 (`!pc out. ensures arm
      (\s. aligned_bytes_loaded s (word pc) model_decoder_mc /\
           read PC s=word(pc+136) /\ read X21 s=out)
      (\s. read PC s=word(pc+325548) /\ read X30 s=word(pc+156) /\
           read X0 s=word_add out (word 104) /\ read X1 s=word 0 /\ read X2 s=word 69632)
      (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN ARM_SIM_TAC MODEL_DECODER_EXEC (1--5));;
