(* The detached caller needs X19 and X22 after the payload call. These are
   the actual spills at entry and reloads at the common returning epilogue. *)
let CANDIDATE_SNOW_TRANSPORT_STREAM_SAVE = prove
 (`!pc sp core dst n ctr lr saved19 saved22.
    pc=0xb44cd4 /\ aligned 16 sp /\ n<2 EXP 63 /\
    (n+63) DIV 64 <= 2 EXP 32 - 1 - val(ctr:int32) /\
    nonoverlapping (sp,96) (core,129) /\ nonoverlapping (sp,96) (word pc,908)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word pc /\
          read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word n /\
          read X19 s=saved19 /\ read X22 s=saved22 /\ read X30 s=lr /\ read (memory :> bytes32(word_add core (word 48))) s=ctr /\
          read (memory :> bytes8(word_add core (word 128))) s=word 0)
     (\s. read PC s=word 0xb44358 /\ read SP s=sp /\ read X0 s=core /\
          read X1 s=word_add sp (word 8) /\ read X19 s=core /\ read X20 s=dst /\ read X21 s=word n /\
          read X22 s=word(n MOD 64) /\ read X30 s=word(pc+420) /\
          read (memory :> bytes64(word_add sp (word 8))) s=dst /\
          read (memory :> bytes64(word_add sp (word 16))) s=dst /\
          read (memory :> bytes64(word_add sp (word 24))) s=word(n DIV 64) /\
          read (memory :> bytes64(word_add sp (word 40))) s=lr /\
          read (memory :> bytes64(word_add sp (word 64))) s=saved22 /\
          read (memory :> bytes64(word_add sp (word 88))) s=saved19)
     (MAYCHANGE [PC;SP;X0;X1;X8;X9;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,96)] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
   DISCH_THEN(fun layout -> let fixed=CONJUNCT1 layout in STRIP_ASSUME_TAC(CONJUNCT2 layout) THEN
   MP_TAC(SPEC `n:num` CHACHA20_STREAM_LENGTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_STREAM_START_EXEC (1--13) THEN
   ARM_STEPS_TAC AEAD_STREAM_LIMIT_EXEC (14--16) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[CHACHA20_STREAM_AVAILABLE;CHACHA20_ZX32]) THEN
   SUBGOAL_THEN `read PC s16=word(pc+392)` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
   ARM_STEPS_TAC AEAD_STREAM_EMPTY_CALL_EXEC (17--23) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[fixed] THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CANDIDATE_SNOW_TRANSPORT_STREAM_RESTORE = prove
 (`!pc sp core cursor lr saved19 saved22.
    aligned 16 sp /\ nonoverlapping (sp,96) (word_add core (word 128),1) /\
    nonoverlapping (word pc,908) (word_add core (word 128),1) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word(pc+880) /\
          read SP s=sp /\ read X19 s=core /\ read X22 s=word cursor /\
          read (memory :> bytes64(word_add sp (word 40))) s=lr /\
          read (memory :> bytes64(word_add sp (word 64))) s=saved22 /\
          read (memory :> bytes64(word_add sp (word 88))) s=saved19)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 96) /\ read X19 s=saved19 /\ read X22 s=saved22 /\
          read (memory :> bytes8(word_add core (word 128))) s=word cursor)
     (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X29;X30] ,,
      MAYCHANGE [memory :> bytes(word_add core (word 128),1)] ,, MAYCHANGE [events])`,
   REPEAT STRIP_TAC THEN ARM_SIM_TAC AEAD_STREAM_RETURN_EXEC (1--7) THEN
   SIMP_TAC[WORD_ZX_WORD_SIMPLE;DIMINDEX_8;DIMINDEX_32;DIMINDEX_64;ARITH]);;
