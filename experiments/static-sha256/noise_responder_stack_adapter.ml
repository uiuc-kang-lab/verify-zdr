(* Move the installed DH object, its virtual-method table, and the SHA object to the local adapter. *)
let CANDIDATE_RESPONDER_STACK_ADAPTER = prove
 (`!pc sp receiver out private binding token obj shaobj lr. aligned 16 sp /\ ~(token=word 0) /\
    ALLPAIRS nonoverlapping [(sp,544);(receiver,64)] [(word pc,668)] /\
    nonoverlapping(sp,544)(receiver,64)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_build_responder_mc /\ read PC s=word pc /\
         read SP s=word_add sp(word 544) /\ read X30 s=lr /\ read X0 s=receiver /\ read X1 s=private /\
         read X3 s=binding /\ read X8 s=out /\ read(memory :> bytes64(word_add receiver(word 8))) s=token /\
         read(memory :> bytes64(word_add receiver(word 24))) s=obj /\
         read(memory :> bytes64(word_add receiver(word 32))) s=word 0xbae3e8 /\
         read(memory :> bytes64(word_add receiver(word 40))) s=shaobj)
    (\s. read PC s=word(pc+27788) /\ read SP s=sp /\ read X29 s=word_add sp(word 480) /\
         read X30 s=word(pc+84) /\ read X8 s=word_add sp(word 288) /\
         C_ARGUMENTS [word_add sp(word 8);private] s /\
         read X19 s=out /\ read X20 s=binding /\ read X21 s=private /\ read X22 s=word_add sp(word 64) /\
         read(memory :> bytes64(word_add sp(word 8))) s=token /\
         read(memory :> bytes64(word_add sp(word 24))) s=obj /\
         read(memory :> bytes64(word_add sp(word 32))) s=word 0xbae3e8 /\
         read(memory :> bytes64(word_add sp(word 40))) s=shaobj /\
         read(memory :> bytes64(word_add sp(word 488))) s=lr /\
         read(memory :> bytes64(word_add receiver(word 8))) s=word 0)
    (MAYCHANGE [PC;SP;X0;X8;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,,
     MAYCHANGE [memory :> bytes(word_add sp(word 480),64);memory :> bytes(word_add sp(word 8),56);
                memory :> bytes(word_add receiver(word 8),8)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[ALL;ALLPAIRS;C_ARGUMENTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `unused_word:int64` `read(memory :> bytes64(word_add receiver(word 16)))` THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `read(memory :> bytes128(word_add receiver(word 16))) s0=word_join (obj:int64) (unused_word:int64)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS;ARITH];ALL_TAC] THEN
  SUBGOAL_THEN `read(memory :> bytes128(word_add receiver(word 32))) s0=word_join (shaobj:int64) (word 0xbae3e8:int64)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS;ARITH];ALL_TAC] THEN
  ARM_STEPS_TAC CANDIDATE_BUILD_RESPONDER_EXEC (1--10) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0;ASSUME `~(token:int64=word 0)`]) THEN ARM_STEPS_TAC CANDIDATE_BUILD_RESPONDER_EXEC (11--21) THEN
  ENSURES_FINAL_STATE_TAC THEN responder_split_lanes THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;
