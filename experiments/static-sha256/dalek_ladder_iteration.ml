let CANDIDATE_DALEK_LADDER_BACKEDGE = prove
 (`!pc previous.
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+520) /\
           read X20 s = word 0 /\ read X23 s = word(bitval previous))
      (\s. read PC s = word(pc+196) /\ read X0 s = word(bitval previous))
      (MAYCHANGE [PC;X0] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP DALEK_LADDER_LOADED) THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_LADDER_EXEC (1--2) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_ZX_BITVAL]);;

let CANDIDATE_DALEK_LADDER_EXHAUSTED = prove
 (`!pc sp (previous:bool).
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+196) /\
           read X29 s = word_add sp (word 256) /\ read X0 s = word(bitval previous) /\
           read (memory :> bytes64(word_add sp (word 216))) s = word 0 /\
           read (memory :> bytes64(word_add sp (word 224))) s = word 0)
      (\s. read PC s = word(pc+880) /\ read X30 s = word(pc+580) /\ read X0 s = word(bitval previous))
      (MAYCHANGE [PC;X8;X10;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DALEK_LADDER_LOADED) THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_LADDER_EXEC (1--4) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_DALEK_LADDER_FIRST_CALL = prove
 (`!pc sp. nonoverlapping (sp,352) (word pc,716)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+528) /\
           read X29 s = word_add sp (word 256) /\ read X20 s = word 1 /\ read X21 s = word 0 /\ read X0 s = word 0)
      (\s. read PC s = word(pc+716) /\ read X30 s = word(pc+548) /\ read X0 s = word_add sp (word 208) /\
           read X1 s = word 1 /\ read X23 s = word 0 /\ read (memory :> bytes64(word_add sp (word 232))) s = word 0)
      (MAYCHANGE [PC;X0;X1;X23;X30] ,, MAYCHANGE [memory :> bytes64(word_add sp (word 232))] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DALEK_LADDER_LOADED) THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_LADDER_EXEC (1--5) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_DALEK_LADDER_FIRST_CHOICE = prove
 (`!pc sp (b:bool).
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+548) /\
           read X29 s = word_add sp (word 256) /\ read X23 s = word 0 /\ read X0 s = word(bitval b) /\
           read (memory :> bytes64(word_add sp (word 232))) s = word 0)
      (\s. read PC s = word(pc+880) /\ read X30 s = word(pc+260) /\ read X0 s = word(bitval b) /\
           read X23 s = word(bitval b) /\ read X20 s = word 0)
      (MAYCHANGE [PC;X0;X8;X20;X23;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN BOOL_CASES_TAC `b:bool` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DALEK_LADDER_LOADED) THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_LADDER_EXEC (1--9) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
