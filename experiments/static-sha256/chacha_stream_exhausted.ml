(* Control reaches the linked unwrap-failure path before any cipher block is applied. *)
let CANDIDATE_CHACHA20_STREAM_FRESH_EXHAUSTED = prove
 (`!pc sp core dst n ctr lr.
    aligned 16 sp /\ n<2 EXP 63 /\ 2 EXP 32-1-val(ctr:int32)<(n+63) DIV 64 /\
    nonoverlapping (sp,96) (word pc,908) /\ nonoverlapping (sp,96) (core,129) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word pc /\
          read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word n /\ read X30 s=lr /\
          read (memory :> bytes32(word_add core (word 48))) s=ctr /\ read (memory :> bytes8(word_add core (word 128))) s=word 0)
     (\s. read PC s=word(pc+136) /\ read SP s=sp /\ read (memory :> bytes64(word_add sp (word 40))) s=lr)
     (MAYCHANGE [PC;SP;X8;X9;X19;X20;X21;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,96)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` CHACHA20_STREAM_LENGTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_STREAM_START_EXEC (1--13) THEN ARM_STEPS_TAC AEAD_STREAM_LIMIT_EXEC (14--16) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CHACHA20_STREAM_AVAILABLE;CHACHA20_ZX32]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
