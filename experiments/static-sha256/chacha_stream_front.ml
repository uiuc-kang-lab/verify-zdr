(* A fresh cipher cursor has no cached bytes. The rounded-up block demand
   is checked before the wrapper builds its in-place full-block descriptor. *)
let CHACHA20_STREAM_MASK63 = CONV_RULE (DEPTH_CONV NUM_RED_CONV)
  (ISPECL [`w:int64`;`6`] (CONJUNCT1 WORD_AND_MASK_WORD));;

let CHACHA20_STREAM_LENGTH = prove
 (`!n. n<2 EXP 63 ==>
    word_ushr (word n:int64) 6 = word(n DIV 64) /\
    word_and (word n:int64) (word 63) = word(n MOD 64) /\
    val(word_ushr (word_add (word n) (word 63):int64) 6) = (n+63) DIV 64`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[word_ushr;VAL_WORD;DIMINDEX_64] THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<2 EXP 63 ==> n<2 EXP 64`] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_SIMP_TAC[CHACHA20_STREAM_MASK63;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `n<2 EXP 63 ==> n<2 EXP 64`];
    REWRITE_TAC[VAL_WORD_USHR;GSYM WORD_ADD;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<2 EXP 63 ==> n+63<2 EXP 64`] THEN CONV_TAC NUM_REDUCE_CONV]);;

let CHACHA20_STREAM_AVAILABLE = prove
 (`!ctr:int32. val(word_zx(word_not ctr):int64) = 2 EXP 32 - 1 - val ctr`,
  SIMP_TAC[VAL_WORD_ZX;DIMINDEX_64;DIMINDEX_32;ARITH;VAL_WORD_NOT]);;

let CANDIDATE_CHACHA20_STREAM_FRESH_BULK = prove
 (`!pc sp core dst n ctr lr.
    pc=0xb44cd4 /\ aligned 16 sp /\ n<2 EXP 63 /\
    (n+63) DIV 64 <= 2 EXP 32 - 1 - val(ctr:int32) /\
    nonoverlapping (sp,96) (core,129) /\ nonoverlapping (sp,96) (word pc,908)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word pc /\
          read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word n /\
          read X30 s=lr /\ read (memory :> bytes32(word_add core (word 48))) s=ctr /\
          read (memory :> bytes8(word_add core (word 128))) s=word 0)
     (\s. read PC s=word 0xb44358 /\ read SP s=sp /\ read X0 s=core /\
          read X1 s=word_add sp (word 8) /\ read X19 s=core /\ read X20 s=dst /\ read X21 s=word n /\
          read X22 s=word(n MOD 64) /\ read X30 s=word(pc+420) /\
          read (memory :> bytes64(word_add sp (word 8))) s=dst /\
          read (memory :> bytes64(word_add sp (word 16))) s=dst /\
          read (memory :> bytes64(word_add sp (word 24))) s=word(n DIV 64) /\
          read (memory :> bytes64(word_add sp (word 40))) s=lr)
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
(* Store the number of consumed cache bytes and return to the saved link. *)
let CANDIDATE_CHACHA20_STREAM_RETIRE = prove
 (`!pc sp core cursor lr.
    aligned 16 sp /\ nonoverlapping (sp,96) (word_add core (word 128),1) /\
    nonoverlapping (word pc,908) (word_add core (word 128),1) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word(pc+880) /\
          read SP s=sp /\ read X19 s=core /\ read X22 s=word cursor /\
          read (memory :> bytes64(word_add sp (word 40))) s=lr)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 96) /\
          read (memory :> bytes8(word_add core (word 128))) s=word cursor)
     (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X29;X30] ,,
      MAYCHANGE [memory :> bytes(word_add core (word 128),1)] ,, MAYCHANGE [events])`,
   REPEAT STRIP_TAC THEN ARM_SIM_TAC AEAD_STREAM_RETURN_EXEC (1--7) THEN
   SIMP_TAC[WORD_ZX_WORD_SIMPLE;DIMINDEX_8;DIMINDEX_32;DIMINDEX_64;ARITH]);;

let CANDIDATE_CHACHA20_STREAM_ALIGNED_EXIT = prove
 (`!pc sp core lr.
    aligned 16 sp /\ nonoverlapping (sp,96) (word_add core (word 128),1) /\
    nonoverlapping (word pc,908) (word_add core (word 128),1) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word(pc+420) /\
          read SP s=sp /\ read X19 s=core /\ read X22 s=word 0 /\
          read (memory :> bytes64(word_add sp (word 40))) s=lr)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 96) /\
          read (memory :> bytes8(word_add core (word 128))) s=word 0)
     (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X29;X30] ,,
      MAYCHANGE [memory :> bytes(word_add core (word 128),1)] ,, MAYCHANGE [events])`,
   REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_STREAM_EMPTY_CALL_EXEC [1] THEN
   ARM_STEPS_TAC AEAD_STREAM_RETURN_EXEC (2--8) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
