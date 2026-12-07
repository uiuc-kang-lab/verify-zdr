(* After any cached prefix has been consumed, the same descriptor drives
   ApplyBlocksCtx for the remaining input. All writes are in the local frame. *)
let CANDIDATE_CHACHA20_STREAM_DISPATCH = prove
 (`!pc sp core dst n lr.
    pc=0xb44cd4 /\ aligned 16 sp /\ n<2 EXP 63 /\ nonoverlapping (sp,96) (word pc,908) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word(pc+392) /\
          read SP s=sp /\ read X19 s=core /\ read X20 s=dst /\ read X21 s=word n /\
          read (memory :> bytes64(word_add sp (word 40))) s=lr)
     (\s. read PC s=word 0xb44358 /\ read SP s=sp /\ read X0 s=core /\
          read X1 s=word_add sp (word 8) /\ read X19 s=core /\ read X20 s=dst /\ read X21 s=word n /\
          read X22 s=word(n MOD 64) /\ read X30 s=word(pc+420) /\
          read (memory :> bytes64(word_add sp (word 8))) s=dst /\
          read (memory :> bytes64(word_add sp (word 16))) s=dst /\
          read (memory :> bytes64(word_add sp (word 24))) s=word(n DIV 64) /\
          read (memory :> bytes64(word_add sp (word 40))) s=lr)
     (MAYCHANGE [PC;X0;X1;X8;X22;X30] ,, MAYCHANGE [memory :> bytes(word_add sp (word 8),24)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun g->let fixed=CONJUNCT1 g in STRIP_ASSUME_TAC(CONJUNCT2 g) THEN
  MP_TAC(SPEC `n:num` CHACHA20_STREAM_LENGTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_STREAM_EMPTY_CALL_EXEC (1--7) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[fixed] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;
let CANDIDATE_CHACHA20_STREAM_DISPATCH_SHORT = prove
 (`!pc sp core dst n lr.
    pc=0xb44cd4 /\ aligned 16 sp /\ n<64 /\
    ALLPAIRS nonoverlapping [(sp,96);(word_sub sp (word 176),176)] [(word pc,908);(word 0xb44358,872)] ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word(pc+392) /\
          aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\ read SP s=sp /\ read X19 s=core /\
          read X20 s=dst /\ read X21 s=word n /\ read (memory :> bytes64(word_add sp (word 40))) s=lr)
     (\s. read PC s=word(pc+420) /\ read SP s=sp /\ read X19 s=core /\ read X20 s=dst /\ read X21 s=word n /\
          read X22 s=word n /\ read (memory :> bytes64(word_add sp (word 40))) s=lr)
     (MAYCHANGE [PC;X0;X1;X8;X22;X30] ,, MAYCHANGE [memory :> bytes(word_add sp (word 8),24);
              memory :> bytes(word_sub sp (word 176),176)] ,, MAYCHANGE [events])`,
  let rules=[SOME_FLAGS;CHACHA20_STREAM_BULK_IMAGE] in
  REPEAT GEN_TAC THEN REWRITE_TAC(ALL::ALLPAIRS::rules) THEN
  DISCH_THEN(fun pre->let fix=CONJUNCT1 pre in STRIP_ASSUME_TAC(CONJUNCT2 pre) THEN
  SUBGOAL_THEN `n<2 EXP 63 /\ n DIV 64=0 /\ n MOD 64=n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_LT;MOD_LT] THEN ASM_ARITH_TAC;ALL_TAC] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`core:int64`;`dst:int64`;`n:num`;`lr:int64`] CANDIDATE_CHACHA20_STREAM_DISPATCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[ACCEPT_TAC fix;FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  REWRITE_TAC rules THEN ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s1" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`0xb44358`;`word_sub sp (word 176):int64`;`word_add sp (word 8):int64`;`word(pc+420):int64`] CANDIDATE_CHACHA20_BULK_EMPTY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
  REWRITE_TAC(rules@[WORD_RULE `word_add (word_sub sp (word 176)) (word 176):int64=sp`;
                      WORD_RULE `word_add (word_add sp (word 8)) (word 16):int64=word_add sp (word 24)`]) THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s2" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
