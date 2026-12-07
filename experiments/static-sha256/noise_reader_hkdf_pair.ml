(* Preserve both independent HKDF outputs. The first output passes through
   offset 352 to its later register spills. The second goes into Snow's setter. *)
let CANDIDATE_NOISE_READER_HKDF_BOTH_VALUES = prove
 (`!pc sp ck k. pc=0xb06660 /\ aligned 16 sp /\ val sp + 560 < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(sp,560)] [(word pc,2136);(word 0xb4153c,24)]
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ aligned_bytes_loaded s (word 0xb4153c) clear_bytes_mc /\
            read PC s = word(pc+308) /\ read SP s=sp /\ read X29 s = word_add sp (word 560) /\
            read(memory :> bytes256(word_add sp (word 464))) s=ck /\ read(memory :> bytes256(word_add sp (word 384))) s=k)
       (\s. read PC s = word(pc+460) /\ read X1 s=word_add sp (word 496) /\
            read(memory :> bytes256(word_add sp (word 352))) s=ck /\ read(memory :> bytes256(word_add sp (word 384))) s=k /\
            read(memory :> bytes256(word_add sp (word 424))) s=word 0)
       (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 496),33);memory :> bytes(word_add sp (word 424),32);
                   memory :> bytes(word_add sp (word 352),32)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;CIPHER_HKDF_CLEAR_IMAGE;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
   DISCH_THEN(fun guards -> let phys=CONJUNCT1 guards in STRIP_ASSUME_TAC(CONJUNCT2 guards) THEN ENSURES_INIT_TAC "s0" THEN
   FIRST_ASSUM(fun th->if is_eq(concl th) && rhs(concl th)=`ck:256 word` then
     STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]
       (CONV_RULE (READ_MEMORY_SPLIT_CONV 1) th))) else failwith "first HKDF output") THEN
   ARM_STEPS_TAC CIPHER_READER_AFTER_HKDF_EXEC (1--3) THEN
   MP_TAC(SPECL [`word_add sp (word 496):int64`;`33`;`0xb4153c`;`word(pc+320):int64`] CLEAR_BYTES_SUBROUTINE_CORRECT) THEN
   ANTS_TAC THENL [REPEAT CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;
     REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
     ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a+560<b ==> a+496<b`] THEN ASM_ARITH_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
   REWRITE_TAC[CIPHER_HKDF_CLEAR_IMAGE;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
   ARM_BIGSTEP_TAC CIPHER_READER_AFTER_HKDF_EXEC "s4" THEN
   TRY(ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH] THEN REWRITE_TAC[phys] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
   ARM_STEPS_TAC CIPHER_READER_AFTER_HKDF_EXEC (5--39) THEN ENSURES_FINAL_STATE_TAC THEN
   ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_SIMD_REGS;MODIFIABLE_GPRS;SOME_FLAGS] THEN
   CONJ_TAC THENL [CONV_TAC(READ_MEMORY_SPLIT_CONV 1);CONV_TAC(READ_MEMORY_SPLIT_CONV 5)] THEN
   REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
   CONV_TAC WORD_REDUCE_CONV));;
